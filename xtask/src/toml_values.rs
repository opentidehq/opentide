//! `cargo xtask check-toml-values`: `toml::Value`, `toml::Table` and
//! `toml::map` appear in the workspace's library code only in the modules
//! this file lists (#1967).
//!
//! The rule is in `crates/AGENTS.md`: `opentide_core::json::Json` holds every
//! value opentide owns or writes; `toml::Value` and `toml::Table` appear only
//! where TOML text is read or written, deserialised straight into a typed
//! struct or a `Json`, never as an in-memory settings map (TOML has no null
//! and no integer past `i64`). A crate-local converter between the three
//! value types is a review finding; this check keeps the number of places that
//! can hold one from growing unseen.
//!
//! The scan is lexical, over `crates/*/src` and `bindings/*/src`. It strips
//! comments and the contents of string and character literals first, so a
//! doc comment or a message that names `toml::Value` is no use. It leaves out
//! test code: a `#[cfg(test)]` item (or a file whose module declaration
//! carries the attribute, `#[cfg(test)] mod tests;`), a `tests`, `benches` or
//! `examples` directory. It does not scan `xtask` itself, which is tooling
//! that reads and writes TOML files throughout, or `toml_edit`, whose
//! `Value` is a format-preserving document node, not a settings map.
//!
//! An allow-list entry names a file and why it is a legitimate TOML text
//! boundary. An entry whose file no longer has a hit fails too, so the list
//! only shrinks as the code moves off `toml::Value`.

use anyhow::{Context, Result};
use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// One module that may name `toml::Value`, `toml::Table` or `toml::map`.
#[derive(Debug, Clone, Copy)]
pub struct Allowed {
    /// The file, from the repository root, with `/` separators.
    pub path: &'static str,
    /// Why this module is a TOML text boundary.
    pub why: &'static str,
}

/// The modules that may use the TOML value types.
///
/// Add a module only when it reads or writes TOML text and converts it once,
/// at that boundary, into a typed struct or a `Json`. A crate-local converter
/// between `Json`, `serde_json::Value` and `toml` does not belong here: it is
/// a finding to fix (`crates/AGENTS.md`).
pub const ALLOWED: &[Allowed] = &[
    Allowed {
        path: "crates/opentide-cli/src/commands/doctor.rs",
        why: "Reader: `toml_problem` parses a configuration file only to report its syntax error \
              and position; the table is dropped.",
    },
    Allowed {
        path: "crates/opentide-cli/src/commands/home.rs",
        why: "Reader: the home screen's count of enabled platforms and tenants, read from the \
              platform files' TOML text.",
    },
    Allowed {
        path: "crates/opentide-cli/src/commands/setup/mod.rs",
        why: "Writer, with a known exception: `promotion_override` edits `deployment.toml`'s \
              `[promotion]` table and writes the TOML text back, but builds its `requested` \
              settings as an in-memory `toml::Table` and `promotion_defaults` returns one \
              (#1967: move to the typed promotion settings or a `Json` object).",
    },
    Allowed {
        path: "crates/opentide-cli/src/commands/setup/run.rs",
        why: "Known exception: reads `enabled` from `setup::promotion_defaults()`, the \
              `toml::Table` of commands/setup/mod.rs; it leaves with that function (#1967).",
    },
    Allowed {
        path: "crates/opentide-cli/src/redact.rs",
        why: "Reader: walks the TOML text of the workspace's `sharing.toml` and platform files \
              to collect the secrets and tenant identifiers the redactor masks.",
    },
    Allowed {
        path: "crates/opentide-compile/src/ci/mod.rs",
        why: "Reader: scans a configuration file's TOML text for the `$NAME` environment \
              references its values name (`env_references`, `tenant_variables`). Known \
              looseness: `tenants_of` hands `toml::Value`s between its own functions.",
    },
    Allowed {
        path: "crates/opentide-connectors/src/drift/policy.rs",
        why: "Reader: parses `drift.toml`'s TOML text once and checks each key and value by \
              hand, so that every fault is `drift_policy_invalid` with a message that names \
              the rule; the result is the typed `Policy`.",
    },
    Allowed {
        path: "crates/opentide-core/src/datasets.rs",
        why: "Reader: `DeclaredDatasets::from_visibility` reads a `visibility.toml` into its \
              typed `DeclaredDatasets`.",
    },
    Allowed {
        path: "crates/opentide-schema/src/pins.rs",
        why: "Reader: `PinTable::parse` reads the pin files' TOML text into a typed table.",
    },
    Allowed {
        path: "crates/opentide-analysis/src/tide/elastic.rs",
        why: "Reader: `elastic_tenants` reads the tenants' name and version from an Elastic \
              platform file's TOML text.",
    },
    Allowed {
        path: "crates/opentide-analysis/src/tide/vocab_model.rs",
        why: "Reader: `parse_vocab` reads a vocabulary file's TOML text into the editor's \
              typed `Vocab`.",
    },
];

/// A line of a file that names one of the TOML value types.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hit {
    /// 1-based line number.
    pub line: usize,
    /// The line, trimmed.
    pub text: String,
}

/// What the scan of one file found.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Scan {
    /// The uses outside comments, literals and test code.
    pub hits: Vec<Hit>,
    /// The names of `#[cfg(test)] mod name;` declarations: files that hold
    /// test code only.
    pub test_modules: Vec<String>,
}

/// A failure of the rule.
#[derive(Debug, PartialEq, Eq)]
pub enum Violation {
    /// A use outside the allow-list.
    Unlisted {
        /// The file.
        path: String,
        /// The use.
        hit: Hit,
    },
    /// An allow-list entry for a file that does not exist.
    MissingFile {
        /// The entry's path.
        path: String,
    },
    /// An allow-list entry for a file with no use left.
    Stale {
        /// The entry's path.
        path: String,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unlisted { path, hit } => write!(
                out,
                "{path}:{}: `{}`: toml::Value, toml::Table and toml::map belong only where TOML \
                 text is read or written (crates/AGENTS.md, \"One value type per job\"): \
                 deserialise into a typed struct or a `Json`, or, for a new TOML text boundary, \
                 list the module in xtask/src/toml_values.rs with the reason",
                hit.line, hit.text
            ),
            Self::MissingFile { path } => write!(
                out,
                "xtask/src/toml_values.rs lists {path}, which is not a scanned source file: \
                 remove or fix the entry"
            ),
            Self::Stale { path } => write!(
                out,
                "xtask/src/toml_values.rs lists {path}, which no longer names toml::Value, \
                 toml::Table or toml::map: remove the entry"
            ),
        }
    }
}

/// The result of the check.
#[derive(Debug, Default)]
pub struct Report {
    /// The source files scanned.
    pub files: usize,
    /// The uses in allow-listed files.
    pub allowed_hits: usize,
    /// What failed.
    pub violations: Vec<Violation>,
}

impl Report {
    /// Whether every use is in an allow-listed module and every entry is used.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.violations.is_empty()
    }
}

/// A source file: its path from the repository root (`/` separators) and text.
pub type Source = (String, String);

/// The names after `toml::` that are a value type of the `toml` crate.
const VALUE_TYPES: &[&str] = &["Value", "Table", "Map", "map", "value"];

/// Checks `sources` (the files of `crates/*/src` and `bindings/*/src`) against
/// `allowed`.
#[must_use]
pub fn check(sources: &[Source], allowed: &[Allowed]) -> Report {
    let scans: Vec<(&str, Scan)> = sources
        .iter()
        .map(|(path, text)| (path.as_str(), scan(text)))
        .collect();
    let excluded = excluded_by_declaration(&scans);

    let mut report = Report::default();
    let mut used = BTreeSet::new();
    for (path, found) in &scans {
        if is_test_path(path) || excluded.iter().any(|entry| entry.covers(path)) {
            continue;
        }
        report.files += 1;
        if found.hits.is_empty() {
            continue;
        }
        if allowed.iter().any(|entry| entry.path == *path) {
            report.allowed_hits += found.hits.len();
            used.insert(*path);
            continue;
        }
        for hit in &found.hits {
            report.violations.push(Violation::Unlisted {
                path: (*path).to_owned(),
                hit: hit.clone(),
            });
        }
    }
    for entry in allowed {
        let scanned = scans
            .iter()
            .any(|(path, _)| *path == entry.path && !is_test_path(path));
        if !scanned {
            report.violations.push(Violation::MissingFile {
                path: entry.path.to_owned(),
            });
        } else if !used.contains(entry.path) {
            report.violations.push(Violation::Stale {
                path: entry.path.to_owned(),
            });
        }
    }
    report
}

/// A file or directory that a `#[cfg(test)] mod name;` declaration names.
struct Excluded {
    /// `dir/name.rs` or `dir/name/mod.rs`.
    files: [String; 2],
    /// `dir/name/`.
    dir: String,
}

impl Excluded {
    fn covers(&self, path: &str) -> bool {
        self.files.iter().any(|file| file == path) || path.starts_with(&self.dir)
    }
}

/// The files the scans' `#[cfg(test)] mod name;` declarations leave out.
fn excluded_by_declaration(scans: &[(&str, Scan)]) -> Vec<Excluded> {
    let mut excluded = Vec::new();
    for (path, found) in scans {
        if found.test_modules.is_empty() {
            continue;
        }
        let module_dir = module_dir(path);
        for name in &found.test_modules {
            excluded.push(Excluded {
                files: [
                    format!("{module_dir}{name}.rs"),
                    format!("{module_dir}{name}/mod.rs"),
                ],
                dir: format!("{module_dir}{name}/"),
            });
        }
    }
    excluded
}

/// The directory (with a trailing `/`) in which `path`'s child modules live:
/// beside `lib.rs`, `main.rs` and `mod.rs`, else in a directory named for the
/// file.
fn module_dir(path: &str) -> String {
    let (dir, file) = path.rsplit_once('/').unwrap_or(("", path));
    let prefix = if dir.is_empty() {
        String::new()
    } else {
        format!("{dir}/")
    };
    match file.strip_suffix(".rs") {
        Some("lib" | "main" | "mod") | None => prefix,
        Some(stem) => format!("{prefix}{stem}/"),
    }
}

/// Whether `path` is test code by where it lives: a `tests`, `benches` or
/// `examples` directory, or a file named `tests.rs`.
fn is_test_path(path: &str) -> bool {
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        if parts.peek().is_some() {
            if matches!(part, "tests" | "benches" | "examples") {
                return true;
            }
        } else {
            return part == "tests.rs";
        }
    }
    false
}

/// Reads the files the check scans: every `.rs` file under `crates/*/src` and
/// `bindings/*/src` of the repository at `root`.
///
/// # Errors
///
/// A directory or file that cannot be read.
pub fn read_sources(root: &Path) -> Result<Vec<Source>> {
    let mut sources = Vec::new();
    for group in ["crates", "bindings"] {
        let group_dir = root.join(group);
        if !group_dir.is_dir() {
            continue;
        }
        let mut members: Vec<PathBuf> = fs::read_dir(&group_dir)
            .with_context(|| format!("read {}", group_dir.display()))?
            .map(|entry| entry.map(|entry| entry.path()))
            .collect::<Result<_, _>>()
            .with_context(|| format!("read {}", group_dir.display()))?;
        members.sort();
        for member in members {
            let src = member.join("src");
            if src.is_dir() {
                collect(root, &src, &mut sources)?;
            }
        }
    }
    Ok(sources)
}

fn collect(root: &Path, dir: &Path, sources: &mut Vec<Source>) -> Result<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .with_context(|| format!("read {}", dir.display()))?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<Result<_, _>>()
        .with_context(|| format!("read {}", dir.display()))?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect(root, &path, sources)?;
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            let text =
                fs::read_to_string(&path).with_context(|| format!("read {}", path.display()))?;
            let relative = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .components()
                .map(|part| part.as_os_str().to_string_lossy())
                .collect::<Vec<_>>()
                .join("/");
            sources.push((relative, text));
        }
    }
    Ok(())
}

/// Scans one file's text.
#[must_use]
pub fn scan(source: &str) -> Scan {
    let original: Vec<&str> = source.lines().collect();
    let mut code = blank_comments_and_literals(source);
    let test_modules = blank_test_items(&mut code);
    let mut hits = Vec::new();
    for line in toml_value_lines(&code) {
        let text = original.get(line - 1).map_or("", |text| text.trim());
        hits.push(Hit {
            line,
            text: text.to_owned(),
        });
    }
    Scan { hits, test_modules }
}

fn is_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// `source` with comments and the contents of string and character literals
/// replaced by spaces, newlines kept, so that lines still count.
fn blank_comments_and_literals(source: &str) -> Vec<char> {
    let chars: Vec<char> = source.chars().collect();
    let mut out = chars.clone();
    let blank = |out: &mut Vec<char>, from: usize, to: usize| {
        for slot in &mut out[from..to] {
            if *slot != '\n' {
                *slot = ' ';
            }
        }
    };
    let at = |i: usize| chars.get(i).copied().unwrap_or('\0');
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '/' && at(i + 1) == '/' {
            let end = (i..chars.len())
                .find(|&j| chars[j] == '\n')
                .unwrap_or(chars.len());
            blank(&mut out, i, end);
            i = end;
        } else if c == '/' && at(i + 1) == '*' {
            let mut depth = 1;
            let mut j = i + 2;
            while j < chars.len() && depth > 0 {
                if chars[j] == '/' && at(j + 1) == '*' {
                    depth += 1;
                    j += 2;
                } else if chars[j] == '*' && at(j + 1) == '/' {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            blank(&mut out, i, j);
            i = j;
        } else if c == '"' {
            let mut j = i + 1;
            while j < chars.len() && chars[j] != '"' {
                j += if chars[j] == '\\' { 2 } else { 1 };
            }
            let end = (j + 1).min(chars.len());
            blank(&mut out, i, end);
            i = end;
        } else if c == 'r' && (i == 0 || !is_ident(chars[i - 1]) || raw_prefix_b(&chars, i)) {
            let hashes = (i + 1..chars.len())
                .take_while(|&j| chars[j] == '#')
                .count();
            if at(i + 1 + hashes) == '"' {
                let mut j = i + 2 + hashes;
                while j < chars.len()
                    && !(chars[j] == '"' && (1..=hashes).all(|k| at(j + k) == '#'))
                {
                    j += 1;
                }
                let end = (j + 1 + hashes).min(chars.len());
                blank(&mut out, i, end);
                i = end;
            } else {
                i += 1;
            }
        } else if c == '\'' {
            // A character literal (`'x'`, `'\n'`, `'{'`), else a lifetime.
            if at(i + 1) == '\\' {
                let end = (i + 2..chars.len())
                    .find(|&j| chars[j] == '\'')
                    .map_or(chars.len(), |j| j + 1);
                blank(&mut out, i, end);
                i = end;
            } else if at(i + 2) == '\'' {
                blank(&mut out, i, i + 3);
                i += 3;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    out
}

/// Whether the `r` at `i` starts a `br"..."` raw byte string.
fn raw_prefix_b(chars: &[char], i: usize) -> bool {
    i >= 1 && chars[i - 1] == 'b' && (i == 1 || !is_ident(chars[i - 2]))
}

/// Blanks every `#[cfg(test)]` item of `code` (and the whole file under
/// `#![cfg(test)]`); returns the names of the `mod name;` declarations among
/// them.
fn blank_test_items(code: &mut [char]) -> Vec<String> {
    let mut modules = Vec::new();
    let mut i = 0;
    while i < code.len() {
        if code[i] != '#' {
            i += 1;
            continue;
        }
        let inner = code.get(i + 1) == Some(&'!');
        let open = i + 1 + usize::from(inner);
        if code.get(open) != Some(&'[') {
            i += 1;
            continue;
        }
        let Some(close) = matching(code, open, '[', ']') else {
            return modules;
        };
        let attribute: String = code[open + 1..close]
            .iter()
            .filter(|c| !c.is_whitespace())
            .collect();
        if !(attribute == "cfg(test)" || attribute.starts_with("cfg(all(test,")) {
            i = close + 1;
            continue;
        }
        if inner {
            blank_slice(code);
            return modules;
        }
        let end = item_end(code, close + 1);
        if let Some(name) = declared_module(&code[close + 1..end]) {
            modules.push(name);
        }
        blank_slice(&mut code[i..end]);
        i = end;
    }
    modules
}

/// Replaces every character but the newlines with a space.
fn blank_slice(code: &mut [char]) {
    for slot in code {
        if *slot != '\n' {
            *slot = ' ';
        }
    }
}

/// The index of the `close` that matches the `open` at `at`.
fn matching(code: &[char], at: usize, open: char, close: char) -> Option<usize> {
    let mut depth = 0_usize;
    for (offset, &c) in code[at..].iter().enumerate() {
        if c == open {
            depth += 1;
        } else if c == close {
            depth -= 1;
            if depth == 0 {
                return Some(at + offset);
            }
        }
    }
    None
}

/// One past the end of the item that starts at `from` (after its attribute):
/// its `;`, or its braces' close, skipping any further attributes.
fn item_end(code: &[char], from: usize) -> usize {
    let mut j = from;
    let mut depth = 0_usize;
    while j < code.len() {
        match code[j] {
            '#' if depth == 0 && code.get(j + 1) == Some(&'[') => {
                match matching(code, j + 1, '[', ']') {
                    Some(close) => j = close,
                    None => return code.len(),
                }
            }
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return j + 1,
            '{' if depth == 0 => {
                return matching(code, j, '{', '}').map_or(code.len(), |close| close + 1);
            }
            _ => {}
        }
        j += 1;
    }
    code.len()
}

/// The name of the module that `item` declares without a body (`mod name;`).
fn declared_module(item: &[char]) -> Option<String> {
    let text: String = item.iter().collect();
    let tokens: Vec<&str> = text
        .split(|c: char| !is_ident(c) && c != ';' && c != '(' && c != ')')
        .filter(|token| !token.is_empty())
        .collect();
    let at = tokens.iter().position(|token| *token == "mod")?;
    let name = tokens.get(at + 1)?.strip_suffix(';')?;
    // Everything before `mod` is a visibility: `pub`, `pub(crate)`.
    tokens[..at]
        .iter()
        .all(|token| token.starts_with("pub") || token.starts_with(['(', ')']))
        .then(|| name.to_owned())
}

/// The 1-based lines of `code` (comments, literals and test items blanked)
/// that name a TOML value type: `toml::Value`, `toml::Table`, `toml::map`, a
/// `toml::{..}` group or `toml::*` that brings one in.
fn toml_value_lines(code: &[char]) -> Vec<usize> {
    let mut lines = Vec::new();
    let mut line = 1;
    let mut i = 0;
    while i < code.len() {
        if code[i] == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        let word_start = i == 0 || !is_ident(code[i - 1]);
        if !(word_start
            && code[i..].starts_with(&['t', 'o', 'm', 'l'])
            && !ident_follows(code, i + 4))
        {
            i += 1;
            continue;
        }
        let mut j = skip_space(code, i + 4);
        if !(code.get(j) == Some(&':') && code.get(j + 1) == Some(&':')) {
            i += 4;
            continue;
        }
        j = skip_space(code, j + 2);
        let names_value_type = match code.get(j) {
            Some('*') => true,
            Some('{') => matching(code, j, '{', '}').is_some_and(|close| {
                words(&code[j + 1..close])
                    .iter()
                    .any(|word| VALUE_TYPES.contains(&word.as_str()))
            }),
            Some(&c) if is_ident(c) => {
                let word: String = code[j..].iter().take_while(|c| is_ident(**c)).collect();
                VALUE_TYPES.contains(&word.as_str())
            }
            _ => false,
        };
        if names_value_type {
            lines.push(line);
        }
        i += 4;
    }
    lines.dedup();
    lines
}

fn ident_follows(code: &[char], at: usize) -> bool {
    code.get(at).is_some_and(|c| is_ident(*c))
}

fn skip_space(code: &[char], mut at: usize) -> usize {
    while code.get(at).is_some_and(|c| c.is_whitespace()) {
        at += 1;
    }
    at
}

fn words(code: &[char]) -> Vec<String> {
    code.split(|c| !is_ident(*c))
        .filter(|word| !word.is_empty())
        .map(|word| word.iter().collect())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hit_lines(source: &str) -> Vec<usize> {
        scan(source).hits.iter().map(|hit| hit.line).collect()
    }

    fn source(path: &str, text: &str) -> Source {
        (path.to_owned(), text.to_owned())
    }

    const ALLOWED_FIXTURE: &[Allowed] = &[Allowed {
        path: "crates/a/src/reader.rs",
        why: "reads the config",
    }];

    #[test]
    fn a_use_is_a_hit() {
        let text =
            "fn f(v: &toml::Value) {}\nfn g() -> toml::Table { todo() }\nuse toml::map::Map;\n";
        assert_eq!(hit_lines(text), [1, 2, 3]);
        let report = check(&[source("crates/a/src/lib.rs", text)], &[]);
        assert!(!report.passed());
        assert_eq!(report.violations.len(), 3);
        let message = report.violations[0].to_string();
        assert!(message.contains("crates/a/src/lib.rs:1:"), "{message}");
    }

    #[test]
    fn the_grouped_and_glob_imports_are_hits() {
        assert_eq!(hit_lines("use toml::{Table, Value};\n"), [1]);
        assert_eq!(
            hit_lines("use toml::{\n    de::Error,\n    Table,\n};\n"),
            [1]
        );
        assert_eq!(hit_lines("use toml::*;\n"), [1]);
        assert_eq!(hit_lines("let v = toml :: Value::Integer(1);\n"), [1]);
        assert_eq!(hit_lines("type T = ::toml::value::Table;\n"), [1]);
    }

    #[test]
    fn the_rest_of_the_toml_crate_is_not() {
        let text = "let t: Config = toml::from_str(s)?;\nlet s = toml::to_string(&c)?;\n\
                    use toml::{de::Error, Datetime};\nuse toml_edit::Value;\nlet x = my_toml::Value;\n\
                    let toml = 1; let _ = toml.Value;\n";
        assert_eq!(hit_lines(text), Vec::<usize>::new());
    }

    #[test]
    fn an_allowed_module_passes_and_another_does_not() {
        let text = "fn read(t: &toml::Table) {}\n";
        let report = check(
            &[
                source("crates/a/src/reader.rs", text),
                source("crates/a/src/other.rs", "fn clean() {}\n"),
            ],
            ALLOWED_FIXTURE,
        );
        assert!(report.passed(), "{:?}", report.violations);
        assert_eq!((report.files, report.allowed_hits), (2, 1));

        let report = check(
            &[
                source("crates/a/src/reader.rs", text),
                source("crates/a/src/other.rs", text),
            ],
            ALLOWED_FIXTURE,
        );
        assert_eq!(report.violations.len(), 1);
        assert!(matches!(
            &report.violations[0],
            Violation::Unlisted { path, .. } if path == "crates/a/src/other.rs"
        ));
    }

    #[test]
    fn an_entry_without_a_use_or_a_file_fails() {
        let report = check(
            &[source("crates/a/src/reader.rs", "fn clean() {}\n")],
            ALLOWED_FIXTURE,
        );
        assert_eq!(
            report.violations,
            [Violation::Stale {
                path: "crates/a/src/reader.rs".to_owned()
            }]
        );
        let report = check(&[], ALLOWED_FIXTURE);
        assert_eq!(
            report.violations,
            [Violation::MissingFile {
                path: "crates/a/src/reader.rs".to_owned()
            }]
        );
        // A test-only file is not a scanned file, so an entry for it is wrong.
        let report = check(
            &[source("crates/a/src/tests.rs", "fn f(_: toml::Value) {}\n")],
            &[Allowed {
                path: "crates/a/src/tests.rs",
                why: "x",
            }],
        );
        assert!(matches!(
            report.violations[..],
            [Violation::MissingFile { .. }]
        ));
    }

    #[test]
    fn comments_and_literals_are_not_hits() {
        let text = r##"// a toml::Value in a comment
/// the toml::Table docs
//! toml::map
/* toml::Value /* nested toml::Table */ still a comment toml::Value */
let a = "a toml::Value in a string";
let b = "an escaped \" quote toml::Table";
let c = r#"raw "toml::map" string"#;
let d = b"toml::Value";
let e = '{';
let f: &'static str = "";
fn real() -> toml::Value {}
"##;
        assert_eq!(hit_lines(text), [11]);
    }

    #[test]
    fn a_literal_that_looks_like_a_comment_does_not_hide_a_use() {
        let text =
            "let url = \"http://x\"; let v: toml::Value;\nlet c = '\"'; let w: toml::Table;\n";
        assert_eq!(hit_lines(text), [1, 2]);
    }

    #[test]
    fn a_test_module_is_not_scanned() {
        let text = "fn lib(_: &toml::Value) {}\n\
                    #[cfg(test)]\n\
                    mod tests {\n\
                    \x20   use toml::Value;\n\
                    \x20   fn t() { let _ = \"}\"; let _: toml::Table; }\n\
                    }\n\
                    fn after(_: &toml::Table) {}\n";
        let found = scan(text);
        assert_eq!(
            found.hits.iter().map(|hit| hit.line).collect::<Vec<_>>(),
            [1, 7]
        );
        assert!(found.test_modules.is_empty());
    }

    #[test]
    fn other_test_attributes_and_items_are_skipped() {
        let text = "#[cfg(all(test, unix))]\nfn a(_: toml::Value) {}\n\
                    #[cfg(test)]\n#[allow(dead_code)]\nfn b() -> [u8; 4] { let _: toml::Table; [0; 4] }\n\
                    #[cfg(test)]\nuse toml::{Table, Value};\n\
                    #[cfg(not(test))]\nfn c(_: toml::Value) {}\n\
                    #[cfg(feature = \"x\")]\nfn d(_: toml::Value) {}\n";
        assert_eq!(hit_lines(text), [9, 11]);
        assert_eq!(
            hit_lines("#![cfg(test)]\nfn a(_: toml::Value) {}\n"),
            Vec::<usize>::new()
        );
    }

    #[test]
    fn a_declared_test_module_leaves_its_file_out() {
        let lib = "#[cfg(test)]\nmod tests;\n#[cfg(test)]\npub(crate) mod fixtures;\nmod real;\n";
        let found = scan(lib);
        assert_eq!(found.test_modules, ["tests", "fixtures"]);
        let use_ = "fn f(_: toml::Value) {}\n";
        let report = check(
            &[
                source("crates/a/src/lib.rs", lib),
                source("crates/a/src/tests.rs", use_),
                source("crates/a/src/fixtures/mod.rs", use_),
                source("crates/a/src/fixtures/deep.rs", use_),
                source("crates/a/src/real.rs", use_),
            ],
            &[],
        );
        assert_eq!(report.violations.len(), 1, "{:?}", report.violations);
        assert!(matches!(
            &report.violations[0],
            Violation::Unlisted { path, .. } if path == "crates/a/src/real.rs"
        ));

        // A module file's children live in a directory named for it.
        let parent = "#[cfg(test)]\nmod helper_tests;\n";
        let report = check(
            &[
                source("crates/a/src/gen.rs", parent),
                source("crates/a/src/gen/helper_tests.rs", use_),
                source("crates/a/src/helper_tests.rs", use_),
            ],
            &[],
        );
        assert_eq!(report.violations.len(), 1);
        assert!(matches!(
            &report.violations[0],
            Violation::Unlisted { path, .. } if path == "crates/a/src/helper_tests.rs"
        ));
    }

    #[test]
    fn test_directories_are_not_scanned() {
        let text = "fn f(_: toml::Value) {}\n";
        let report = check(
            &[
                source("crates/a/tests/x.rs", text),
                source("crates/a/src/tests/x.rs", text),
                source("crates/a/benches/x.rs", text),
                source("crates/a/src/tests.rs", text),
            ],
            &[],
        );
        assert!(report.passed());
        assert_eq!(report.files, 0);
    }

    #[test]
    fn the_listed_modules_have_reasons() {
        for entry in ALLOWED {
            assert!(entry.why.len() > 20, "{}: say why", entry.path);
            assert!(!entry.path.contains('\\'), "{}", entry.path);
        }
        let paths: BTreeSet<_> = ALLOWED.iter().map(|entry| entry.path).collect();
        assert_eq!(paths.len(), ALLOWED.len(), "a module is listed twice");
    }
}
