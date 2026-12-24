//! HarfangLab's YARA forms (harfanglab-1.0 1.2 and 1.3, yara-1.0): the codes
//! a scan of a block decides without a YARA parser, the rule name deploy
//! derives from the Tide rule `name`, and the texts deploy sends.
//!
//! - [`YARA_MODULES`], [`YARA_KEYWORDS`]: the language's modules and
//!   keywords (`opentide-analysis` tests them against the YARA catalog);
//! - [`blank`], [`rule_headers`], [`signature_codes`]: the scan of a
//!   signature;
//! - [`yara_name`], [`rule_name_problem`]: the rule name deploy writes, and
//!   what libyara would refuse of the Tide rule `name`;
//! - [`context_accepted`], [`file_context`], [`decomposed_context`], [`os_names`],
//!   [`deployed_signature`]:
//!   what deploy sends;
//! - [`block_codes`]: the named check `harfanglab_rule_shape`.

use std::collections::BTreeSet;
use std::sync::OnceLock;

use regex::Regex;

use crate::tree::{Node, Value};
use crate::vocab::quote;

/// The modules the YARA language knows: YARA-X's default modules, less `vt`
/// (#1225; `opentide-yara`'s generated catalogue, which `opentide-analysis`'s
/// tests compare).
pub const YARA_MODULES: &[&str] = &[
    "console", "crx", "cuckoo", "dex", "dotnet", "elf", "hash", "lnk", "macho", "math", "pe",
    "string", "time", "zip",
];

/// libyara 4.5's reserved words: none of them can name a rule.
pub const YARA_KEYWORDS: &[&str] = &[
    "all",
    "and",
    "any",
    "ascii",
    "at",
    "base64",
    "base64wide",
    "condition",
    "contains",
    "defined",
    "endswith",
    "entrypoint",
    "false",
    "filesize",
    "for",
    "fullword",
    "global",
    "icontains",
    "iendswith",
    "iequals",
    "import",
    "in",
    "include",
    "int16",
    "int16be",
    "int32",
    "int32be",
    "int8",
    "int8be",
    "istartswith",
    "matches",
    "meta",
    "nocase",
    "none",
    "not",
    "of",
    "or",
    "private",
    "rule",
    "startswith",
    "strings",
    "them",
    "true",
    "uint16",
    "uint16be",
    "uint32",
    "uint32be",
    "uint8",
    "uint8be",
    "wide",
    "xor",
];

/// The scan contexts a HarfangLab meta `context` joins with commas, without
/// blanks (harfanglab-1.0 1.3, YARA profile; `process`, `thread` and `file.pdf`
/// from HarfangLab 6.3.25, #4211). `opentide-analysis`'s tests compare it with the
/// YARA catalog's `context_values`.
pub const HARFANGLAB_CONTEXTS: &[&str] = &[
    "file",
    "file.elf",
    "file.macho",
    "file.pdf",
    "file.pe",
    "memory",
    "process",
    "thread",
];

/// The `context` deploy writes for `file` in the decomposed form, by
/// `meta.os` (the deployer's `OS_TO_FILE_CONTEXT`).
pub const OS_FILE_CONTEXT: &[(&str, &str)] = &[
    ("Windows", "file.pe"),
    ("MacOS", "file.macho"),
    ("Linux", "file.elf"),
];

/// libyara's longest identifier (yara-1.0 1.1, Dialect).
pub const MAX_IDENTIFIER: usize = 128;

/// The decomposed form's keys; a `yara` object with `signature` sets none of
/// them.
pub const DECOMPOSED_KEYS: &[&str] = &["meta", "strings", "condition", "imports"];

/// The codes the named check `harfanglab_rule_shape` reports.
pub mod codes {
    /// `sigma` and `yara` in one block.
    pub const RULE_KIND: &str = "harfanglab_rule_kind";
    /// `signature` beside a decomposed key.
    pub const YARA_FORM: &str = "harfanglab_yara_form";
    /// A decomposed body that writes a header deploy writes.
    pub const SECTION_HEADER: &str = "harfanglab_yara_section_header";
    /// A decomposed import YARA does not know.
    pub const IMPORT: &str = "harfanglab_yara_import";
    /// The rule name deploy derives from `name` is one libyara refuses.
    pub const RULE_NAME: &str = "harfanglab_yara_rule_name";
    /// A `meta.os` value that is not `Windows`, `MacOS` or `Linux`, or a list that is empty or
    /// names a system twice.
    pub const YARA_OS: &str = "harfanglab_yara_os";
    /// A numeric `meta.score` outside 0..100.
    pub const YARA_SCORE: &str = "harfanglab_yara_score";
    /// An `include` directive, which no platform resolves.
    pub const INCLUDE: &str = "yara_include";
    /// A signature with no rule to deploy.
    pub const EMPTY_SIGNATURE: &str = "yara_empty_signature";
    /// Two rules of a signature with one name.
    pub const DUPLICATE_RULE: &str = "yara_duplicate_rule";
}

/// Whether the character before `at` in `text` lets a keyword start there:
/// none, or one that is not alphanumeric, `_`, `$`, `#`, `@` or `!`.
fn starts_word(text: &str, at: usize) -> bool {
    text.get(..at).is_some_and(|head| {
        head.chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || matches!(c, '_' | '$' | '#' | '@' | '!')))
    })
}

fn regex(cell: &'static OnceLock<Regex>, pattern: &str) -> &'static Regex {
    cell.get_or_init(|| {
        #[expect(
            clippy::expect_used,
            reason = "a pattern compiled in: a bad one fails every test, never a user's document"
        )]
        Regex::new(pattern).expect("pattern")
    })
}

fn section_header_pattern() -> &'static Regex {
    static CELL: OnceLock<Regex> = OnceLock::new();
    regex(
        &CELL,
        r"(?m)^\s*(?:strings\s*:|condition\s*:|(?:(?:private|global)\s+)*rule\s+[A-Za-z_])",
    )
}

fn include_pattern() -> &'static Regex {
    static CELL: OnceLock<Regex> = OnceLock::new();
    regex(&CELL, r#"include\s*""#)
}

fn rule_pattern() -> &'static Regex {
    static CELL: OnceLock<Regex> = OnceLock::new();
    regex(
        &CELL,
        r"((?:(?:private|global)\s+)*)rule\s+([A-Za-z_][A-Za-z0-9_]*)",
    )
}

/// `text` with comments and the insides of string and regexp literals turned
/// into spaces, as libyara's lexer reads them. Offsets and line
/// breaks are kept; the quotes of a string and the slashes of a regexp stay.
#[must_use]
pub fn blank(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = bytes.to_vec();
    let size = bytes.len();
    let mut index = 0;
    let space = |out: &mut Vec<u8>, from: usize, to: usize, keep_breaks: bool| {
        for byte in &mut out[from..to] {
            if !(keep_breaks && *byte == b'\n') {
                *byte = b' ';
            }
        }
    };
    while index < size {
        let byte = bytes[index];
        let rest = &bytes[index..];
        if byte == b'/' && !rest.starts_with(b"//") && !rest.starts_with(b"/*") {
            let mut end = index + 1;
            while end < size && bytes[end] != b'/' && bytes[end] != b'\n' {
                end += if bytes[end] == b'\\' { 2 } else { 1 };
            }
            // A `\\` before a multi-byte character skips one byte of it.
            let end = text.ceil_char_boundary(end.min(size));
            space(&mut out, index + 1, end, false);
            index = end + 1;
        } else if rest.starts_with(b"//") {
            let end = rest
                .iter()
                .position(|&b| b == b'\n')
                .map_or(size, |n| index + n);
            space(&mut out, index, end, false);
            index = end;
        } else if rest.starts_with(b"/*") {
            let end = rest
                .get(2..)
                .and_then(|after| after.windows(2).position(|pair| pair == b"*/"))
                .map_or(size, |n| index + 2 + n + 2);
            space(&mut out, index, end, true);
            index = end;
        } else if byte == b'"' {
            let mut end = index + 1;
            while end < size && bytes[end] != b'"' && bytes[end] != b'\n' {
                end += if bytes[end] == b'\\' { 2 } else { 1 };
            }
            let end = text.ceil_char_boundary(end.min(size));
            space(&mut out, index + 1, end, false);
            index = end + 1;
        } else {
            index += 1;
        }
    }
    // Every byte replaced is a whole character's (a space for each of its
    // bytes), so the text stays UTF-8.
    String::from_utf8(out).unwrap_or_else(|_| text.to_owned())
}

/// One `rule` of a signature: its name, modifiers and where its text runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct YaraRuleHeader {
    /// The rule's name.
    pub name: String,
    /// `private rule`.
    pub private: bool,
    /// `global rule`.
    pub global: bool,
    /// Where the rule's header starts.
    pub start: usize,
    /// Where its text ends: the next rule's header, or the end.
    pub end: usize,
}

/// Each rule a signature declares, in order, with the span of its text.
#[must_use]
pub fn rule_headers(signature: &str) -> Vec<YaraRuleHeader> {
    let code = blank(signature);
    let found: Vec<_> = rule_pattern()
        .captures_iter(&code)
        .filter(|captures| {
            captures
                .get(0)
                .is_some_and(|m| starts_word(&code, m.start()))
        })
        .collect();
    let mut headers = Vec::with_capacity(found.len());
    for (index, captures) in found.iter().enumerate() {
        let (Some(whole), Some(modifiers), Some(name)) =
            (captures.get(0), captures.get(1), captures.get(2))
        else {
            continue;
        };
        let modifiers: Vec<&str> = modifiers.as_str().split_whitespace().collect();
        let end = found
            .get(index + 1)
            .and_then(|next| next.get(0))
            .map_or(signature.len(), |next| next.start());
        headers.push(YaraRuleHeader {
            name: name.as_str().to_owned(),
            private: modifiers.contains(&"private"),
            global: modifiers.contains(&"global"),
            start: whole.start(),
            end,
        });
    }
    headers
}

/// The yara-1.0 error codes a scan of `signature` decides: `None` is a
/// signature that is not a string, or blank.
#[must_use]
pub fn signature_codes(signature: Option<&str>) -> BTreeSet<&'static str> {
    let mut found = BTreeSet::new();
    let Some(signature) = signature.filter(|text| !text.trim().is_empty()) else {
        found.insert(codes::EMPTY_SIGNATURE);
        return found;
    };
    let code = blank(signature);
    if include_pattern()
        .find_iter(&code)
        .any(|m| starts_word(&code, m.start()))
    {
        found.insert(codes::INCLUDE);
    }
    let headers = rule_headers(signature);
    if !headers
        .iter()
        .any(|header| !(header.private || header.global))
    {
        found.insert(codes::EMPTY_SIGNATURE);
    }
    let names: BTreeSet<&str> = headers.iter().map(|header| header.name.as_str()).collect();
    if names.len() != headers.len() {
        found.insert(codes::DUPLICATE_RULE);
    }
    found
}

/// The YARA rule name of a rule name: an identifier YARA accepts
/// (`[a-z_][a-z0-9_]*`, never empty). ASCII letters are lowercased, every
/// other character but an ASCII digit or `_` becomes an underscore, and
/// `rule_` goes before a leading digit.
///
/// A name with a character outside ASCII (it would become an underscore, so
/// `é` and `è` would be one identifier), with no letter or digit at all, or
/// that is a YARA keyword (`rule`, `condition`), ends in `_` and the first eight hex digits of the rule's `uuid`, which is
/// unique to the rule. An empty name is `rule_` and those digits.
///
/// Two ASCII names that differ only in punctuation or case (`a b`, `a-b`)
/// still map to one identifier: a compile that holds both refuses them
/// (`opentide-compile`'s `yara_name_clashes`, #3267), and no name is changed to avoid it.
#[must_use]
pub fn yara_name(name: &str, uuid: &str) -> String {
    let mapped: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c.to_ascii_lowercase()
            } else {
                '_'
            }
        })
        .collect();
    let plain = name.is_ascii()
        && mapped.chars().any(|c| c.is_ascii_alphanumeric())
        && !YARA_KEYWORDS.contains(&mapped.as_str());
    let mut identifier = if mapped.starts_with(|c: char| c.is_ascii_digit()) {
        format!("rule_{mapped}")
    } else {
        mapped
    };
    if !plain {
        let digits: String = uuid
            .chars()
            .filter(char::is_ascii_hexdigit)
            .take(8)
            .map(|digit| digit.to_ascii_lowercase())
            .collect();
        if !identifier.ends_with('_') && !identifier.is_empty() {
            identifier.push('_');
        }
        identifier.push_str(&digits);
        if identifier.starts_with(|c: char| c.is_ascii_digit()) {
            identifier.insert_str(0, "rule_");
        }
        if identifier.is_empty() {
            identifier.push_str("rule");
        }
    }
    identifier
}

/// The characters of the Tide rule `name` the advice of [`rule_name_problem`] shows:
/// lowercased, spaces and `-` as `_`, any other character that is not
/// alphanumeric as `_`, and `rule_` before a leading digit. Non-ASCII
/// letters count as alphanumeric and are kept, though libyara refuses them
/// ([`rule_name_problem`]).
fn derived_rule_name(name: &str) -> String {
    let lowered = name.to_lowercase().replace([' ', '-'], "_");
    let mut derived: String = lowered
        .chars()
        .map(|c| {
            if c.is_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if derived.chars().next().is_some_and(char::is_numeric) {
        derived.insert_str(0, "rule_");
    }
    derived
}

/// Why libyara would refuse the rule name of `name`, or `None`: a keyword, or
/// a character other than ASCII letters, digits and `_` (both of the name
/// spelled with `_` for spaces and `-`), or a deployed name ([`yara_name`],
/// with the rule's `uuid` digits where it takes them) over 128 characters
/// (`harfanglab_yara_rule_name`, harfanglab-1.0 1.3).
#[must_use]
pub fn rule_name_problem(name: &str, uuid: &str) -> Option<String> {
    let derived = derived_rule_name(name);
    if YARA_KEYWORDS.contains(&derived.as_str()) {
        return Some(format!(
            "the YARA rule name {} derived from it is a YARA keyword",
            quote(&derived)
        ));
    }
    let ascii = |c: char| c.is_ascii_alphanumeric() || c == '_';
    if derived.is_empty() || !derived.chars().all(ascii) {
        let others: BTreeSet<char> = derived.chars().filter(|c| !ascii(*c)).collect();
        let shown = if others.is_empty() {
            "none".to_owned()
        } else {
            others
                .iter()
                .map(|c| quote(&c.to_string()))
                .collect::<Vec<_>>()
                .join(", ")
        };
        return Some(format!(
            "the YARA rule name {} derived from it keeps {shown}; libyara takes only ASCII \
             letters, digits and _",
            quote(&derived)
        ));
    }
    let length = yara_name(name, uuid).chars().count();
    if length > MAX_IDENTIFIER {
        return Some(format!(
            "the YARA rule name derived from it is {length} characters long; libyara takes at \
             most {MAX_IDENTIFIER}"
        ));
    }
    None
}

/// Whether `value` is a comma-joined list, without blanks, of HarfangLab scan
/// contexts.
#[must_use]
pub fn context_accepted(value: &str) -> bool {
    value
        .split(',')
        .all(|part| HARFANGLAB_CONTEXTS.contains(&part))
}

/// Whether `name` is a system the decomposed form's `meta.os` takes: `Windows`, `MacOS` or
/// `Linux`, spelled so (harfanglab-1.0 1.21).
#[must_use]
pub fn is_known_os(name: &str) -> bool {
    OS_FILE_CONTEXT.iter().any(|(known, _)| *known == name)
}

/// The systems the decomposed form's `meta.os` values name, in order: each value split at its
/// commas, as HarfangLab reads a comma-joined meta `os` (harfanglab-1.0 1.33, #4600), so
/// `'Windows,Linux'` names `Windows` and `Linux`, and `'Windows,'` an empty system after `Windows`.
#[must_use]
pub fn os_systems<'a>(values: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
    values
        .into_iter()
        .flat_map(|value| value.split(','))
        .collect()
}

/// Why harfanglab-1.0 1.21 refuses the decomposed form's `meta.os` (`harfanglab_yara_os`), the
/// systems it names ([`os_systems`]): a list written empty (`empty_list`), a system that is not
/// known ([`is_known_os`]; one with a blank beside a comma is told to drop it, 1.33, #4600), or a
/// system named twice. `None` when it is valid.
#[must_use]
pub fn os_problem(systems: &[&str], empty_list: bool) -> Option<String> {
    if empty_list {
        return Some("meta.os is an empty list".to_owned());
    }
    if let Some(name) = systems.iter().find(|name| !is_known_os(name)) {
        let hint = if name.trim() == *name {
            ""
        } else {
            "; join several systems with commas and no blanks, as in Windows,Linux"
        };
        return Some(format!(
            "meta.os {} is not Windows, MacOS or Linux{hint}",
            quote(name)
        ));
    }
    let mut seen = BTreeSet::new();
    systems
        .iter()
        .find(|name| !seen.insert(**name))
        .map(|name| format!("meta.os names {name} twice"))
}

/// What the decomposed form deploys for the context `file`, by `os`: each system's file context
/// in the order written (harfanglab-1.0 1.14, #4222), `file` itself when none is known.
#[must_use]
pub fn file_context(os: &[&str]) -> String {
    let files: Vec<&str> = os
        .iter()
        .filter_map(|name| {
            OS_FILE_CONTEXT
                .iter()
                .find(|(known, _)| known == name)
                .map(|(_, file)| *file)
        })
        .collect();
    if files.is_empty() {
        "file".to_owned()
    } else {
        files.join(",")
    }
}

/// The meta `context` the decomposed form deploys: `file` rewritten from `os`
/// ([`file_context`]), every other context kept in place.
#[must_use]
pub fn decomposed_context(contexts: &[String], os: &[&str]) -> String {
    let file = file_context(os);
    contexts
        .iter()
        .map(|context| {
            if context == "file" {
                file.as_str()
            } else {
                context.as_str()
            }
        })
        .collect::<Vec<_>>()
        .join(",")
}

/// The systems a `meta.os` *node* names ([`os_systems`]): one string's, or each string's of a
/// list, in order; nothing for any other value.
#[must_use]
pub fn os_names(os: Option<Node<'_>>) -> Vec<&str> {
    match os.map(|os| (os, os.value())) {
        Some((os, Value::Str(_))) => os_systems(os.as_str()),
        Some((_, Value::Seq(items))) => os_systems(items.iter().filter_map(|item| item.as_str())),
        _ => Vec::new(),
    }
}

/// The lowest and highest numeric meta `score` (harfanglab-1.0 1.14).
pub const SCORE_RANGE: std::ops::RangeInclusive<i64> = 0..=100;

/// `signature` as deploy sends it: `\n` line endings, and a trailing newline
/// if it has none. yara-1.0 allows nothing else: blank lines, at the end or
/// anywhere, are sent as written.
#[must_use]
pub fn deployed_signature(signature: &str) -> String {
    let text = opentide_core::text::universal_newlines(signature).into_owned();
    if text.ends_with('\n') {
        text
    } else {
        text + "\n"
    }
}

/// The value at `key` of a mapping, `None` when the key is absent or the
/// node is no mapping. A key written with a `null` value is present.
fn entry<'n>(node: Node<'n>, key: &str) -> Option<Node<'n>> {
    match node.value() {
        Value::Map(_) => node.get(key),
        _ => None,
    }
}

/// Whether `key` holds a value that is not `null`.
fn set(node: Node<'_>, key: &str) -> bool {
    entry(node, key).is_some_and(|value| !matches!(value.value(), Value::Null))
}

/// The constraint and YARA codes a raw `configurations.harfanglab` mapping
/// breaks (`block_codes`): the named check `harfanglab_rule_shape`.
/// `harfanglab_yara_rule_name` needs the Tide rule `name` and is the rule's
/// check ([`rule_name_problem`]); `yara_signature_alias` needs the YAML node
/// graph and is `opentide validate`'s.
#[must_use]
pub fn block_codes(block: Node<'_>) -> BTreeSet<&'static str> {
    let mut found = BTreeSet::new();
    if !matches!(block.value(), Value::Map(_)) {
        return found;
    }
    if set(block, "sigma") && set(block, "yara") {
        found.insert(codes::RULE_KIND);
    }
    let Some(yara) = entry(block, "yara").filter(|yara| matches!(yara.value(), Value::Map(_)))
    else {
        return found;
    };
    // A key written in the block chooses its form, even with an empty value:
    // `signature` with `imports: null` is still both forms.
    if let Some(signature) = entry(yara, "signature") {
        if DECOMPOSED_KEYS.iter().any(|key| entry(yara, key).is_some()) {
            found.insert(codes::YARA_FORM);
        }
        found.extend(signature_codes(signature.as_str()));
        return found;
    }
    for key in ["strings", "condition"] {
        if let Some(body) = entry(yara, key).and_then(|body| body.as_str())
            && section_header_pattern().is_match(body)
        {
            found.insert(codes::SECTION_HEADER);
        }
    }
    if let Some(meta) = entry(yara, "meta") {
        // A value that is not a string is the schema check's type error.
        if let Some(os) = entry(meta, "os") {
            let problem = match os.value() {
                Value::Seq(values) => os_problem(&os_names(Some(os)), values.is_empty()),
                _ => os
                    .as_str()
                    .and_then(|_| os_problem(&os_names(Some(os)), false)),
            };
            if problem.is_some() {
                found.insert(codes::YARA_OS);
            }
        }
        if let Some(Value::Int(score)) = entry(meta, "score").map(Node::value)
            && !SCORE_RANGE.contains(&score)
        {
            found.insert(codes::YARA_SCORE);
        }
    }
    if let Some(Value::Seq(imports)) = entry(yara, "imports").map(Node::value)
        && imports.iter().any(|module| {
            module
                .as_str()
                .is_none_or(|module| !YARA_MODULES.contains(&module))
        })
    {
        found.insert(codes::IMPORT);
    }
    found
}

/// `configurations.harfanglab.yara.signature`, from the rule's root.
pub const SIGNATURE_PATH: [&str; 4] = ["configurations", "harfanglab", "yara", "signature"];

/// Whether the rule `root` writes `configurations.harfanglab.yara.signature`
/// as a YAML alias (`signature: *name`, `signature_is_aliased`): what the
/// block deploys must be written in the block (`yara_signature_alias`). An
/// alias shares its anchor's node, so its value starts where the anchor is,
/// before the key that holds it.
#[must_use]
pub fn signature_is_aliased(root: Node<'_>) -> bool {
    aliased_signature(root).is_some()
}

/// The node a `signature` written as an alias names (its anchor's), when
/// it is one ([`signature_is_aliased`]): the finding is placed there.
#[must_use]
pub fn aliased_signature(root: Node<'_>) -> Option<Node<'_>> {
    let [configurations, harfanglab, yara, signature] = SIGNATURE_PATH;
    let block = entry(root, configurations)
        .and_then(|c| entry(c, harfanglab))
        .and_then(|b| entry(b, yara))?;
    let Value::Map(_) = block.value() else {
        return None;
    };
    block
        .entry(signature)
        .filter(|entry| entry.value.start().index() < entry.key.start().index())
        .map(|entry| entry.value)
}

/// The advisories `opentide lint` reports on a HarfangLab YARA rule
/// (warnings, never a failure).
pub const ADVISORY_CODES: [&str; 2] = ["harfanglab_yara_context", "yara_meta_missing"];

/// `meta.context`, from the rule's root.
pub const CONTEXT_PATH: [&str; 5] = ["configurations", "harfanglab", "yara", "meta", "context"];

/// The contexts HarfangLab expects, as the advisories name them.
fn contexts_text() -> String {
    format!("a comma-joined list of {}", HARFANGLAB_CONTEXTS.join(", "))
}

fn meta_pattern() -> &'static Regex {
    static CELL: OnceLock<Regex> = OnceLock::new();
    regex(&CELL, r"meta\s*:")
}

fn section_after_meta_pattern() -> &'static Regex {
    static CELL: OnceLock<Regex> = OnceLock::new();
    regex(&CELL, r"(?:strings|condition)\s*:")
}

fn context_pattern() -> &'static Regex {
    static CELL: OnceLock<Regex> = OnceLock::new();
    regex(&CELL, r"context\s*=\s*")
}

/// The first match of `pattern` in `code[from..to]` that starts a word.
fn find_word(pattern: &Regex, code: &str, from: usize, to: usize) -> Option<(usize, usize)> {
    pattern
        .find_iter(code.get(..to)?)
        .filter(|m| m.start() >= from && starts_word(code, m.start()))
        .map(|m| (m.start(), m.end()))
        .next()
}

/// A HarfangLab profile warning on a signature, at a byte offset into it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct YaraAdvisory {
    /// `yara_meta_missing` or `harfanglab_yara_context`.
    pub code: &'static str,
    /// The message `opentide lint` prints.
    pub message: String,
    /// Where in the signature it is about.
    pub offset: usize,
    /// The YARA rule it is about.
    pub rule: String,
}

/// `yara_meta_missing` and `harfanglab_yara_context` for each non-private
/// rule of a signature (`advisories`).
#[must_use]
pub fn advisories(signature: &str) -> Vec<YaraAdvisory> {
    let code = blank(signature);
    let mut out = Vec::new();
    for header in rule_headers(signature) {
        if header.private {
            continue;
        }
        let span = find_word(meta_pattern(), &code, header.start, header.end).map(|(_, end)| {
            let after = find_word(section_after_meta_pattern(), &code, end, header.end);
            (end, after.map_or(header.end, |(start, _)| start))
        });
        let found = span.and_then(|(from, to)| find_word(context_pattern(), &code, from, to));
        let name = quote(&header.name);
        let Some((key, start)) = found else {
            out.push(YaraAdvisory {
                code: "yara_meta_missing",
                message: format!("YARA rule {name} has no meta context; HarfangLab expects one"),
                offset: header.start,
                rule: header.name.clone(),
            });
            continue;
        };
        // `start` ends a match in `code`, whose blanked bytes are whole
        // characters of `signature`; a slice off a boundary skips the rule.
        let Some(rest) = signature.get(start..) else {
            continue;
        };
        let problem = if let Some(quoted) = rest.strip_prefix('"') {
            let bytes = quoted.as_bytes();
            let mut end = 0;
            while end < bytes.len() && bytes[end] != b'"' && bytes[end] != b'\n' {
                end += if bytes[end] == b'\\' { 2 } else { 1 };
            }
            let value = quoted
                .get(..quoted.ceil_char_boundary(end.min(quoted.len())))
                .unwrap_or(quoted);
            (!context_accepted(value)).then(|| {
                format!(
                    "YARA rule {name} sets meta context {}; HarfangLab expects {}",
                    quote(value),
                    contexts_text()
                )
            })
        } else {
            let written = rest.split('\n').next().unwrap_or_default().trim();
            Some(format!(
                "YARA rule {name} sets meta context to {written}, not a string; HarfangLab \
                 expects {}",
                contexts_text()
            ))
        };
        if let Some(message) = problem {
            out.push(YaraAdvisory {
                code: "harfanglab_yara_context",
                message,
                offset: key,
                rule: header.name.clone(),
            });
        }
    }
    out
}

/// `(code, message)` for the `context` the decomposed form deploys
/// (`decomposed_advisory`), or `None`. It applies on the value deploy writes
/// (harfanglab-1.0 1.3); deploy writes no `context` for an empty list. A
/// `context` that is not a list of strings is the schema check's finding.
#[must_use]
pub fn decomposed_advisory(contexts: Node<'_>, os: &[&str]) -> Option<(&'static str, String)> {
    let Value::Seq(items) = contexts.value() else {
        return None;
    };
    let contexts: Vec<String> = items
        .iter()
        .map(|item| item.as_str().map(str::to_owned))
        .collect::<Option<_>>()?;
    if contexts.is_empty() {
        return Some((
            "yara_meta_missing",
            "meta.context is empty, so deploy writes the YARA rule with no meta context; \
             HarfangLab expects one"
                .to_owned(),
        ));
    }
    let written = decomposed_context(&contexts, os);
    if context_accepted(&written) {
        return None;
    }
    Some((
        "harfanglab_yara_context",
        format!(
            "meta.context deploys as context {}; HarfangLab expects {}",
            quote(&written),
            contexts_text()
        ),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn block(yaml: &str) -> BTreeSet<&'static str> {
        let document = crate::node::load(yaml).unwrap();
        block_codes(document.root_node().unwrap())
    }

    #[test]
    fn signature_codes_follow_the_scan() {
        let codes = |text: &str| signature_codes(Some(text));
        assert!(codes("rule a { condition: true }").is_empty());
        assert_eq!(codes("  \n"), BTreeSet::from([codes::EMPTY_SIGNATURE]));
        assert_eq!(
            signature_codes(None),
            BTreeSet::from([codes::EMPTY_SIGNATURE])
        );
        // Only private or global rules: nothing to deploy.
        assert_eq!(
            codes("private rule p { condition: true }"),
            BTreeSet::from([codes::EMPTY_SIGNATURE])
        );
        assert_eq!(
            codes("include \"x.yar\"\nrule a { condition: true }"),
            BTreeSet::from([codes::INCLUDE])
        );
        // In a comment, a string or a regexp, it is no include and no rule.
        assert!(
            codes("// include \"x\"\nrule a { strings: $s = \"rule b {\" $r = /rule c/ condition: $s }")
                .is_empty()
        );
        assert_eq!(
            codes("rule a { condition: true }\nrule a { condition: false }"),
            BTreeSet::from([codes::DUPLICATE_RULE])
        );
        // Not a keyword in a longer word: `$rule`, `my_rule`.
        assert!(codes("rule a { strings: $rule = \"x\" condition: $rule }").is_empty());
    }

    #[test]
    fn block_codes_of_each_form() {
        assert_eq!(
            block("sigma: {condition: s}\nyara: {signature: 'rule a { condition: true }'}"),
            BTreeSet::from([codes::RULE_KIND])
        );
        // A null `sigma` is no kind.
        assert!(block("sigma: null\nyara: {signature: 'rule a { condition: true }'}").is_empty());
        // `imports: null` beside `signature` is still both forms.
        assert_eq!(
            block("yara: {signature: 'rule a { condition: true }', imports: null}"),
            BTreeSet::from([codes::YARA_FORM])
        );
        assert_eq!(
            block("yara: {strings: \"$a = 1\\ncondition:\", condition: $a}"),
            BTreeSet::from([codes::SECTION_HEADER])
        );
        assert_eq!(
            block("yara: {strings: x, condition: x, imports: [pe, foo]}"),
            BTreeSet::from([codes::IMPORT])
        );
        assert!(block("yara: {strings: x, condition: x, imports: [pe, elf]}").is_empty());
    }

    #[test]
    fn block_codes_of_the_structured_meta() {
        // #4222: `os` one system or a list of distinct ones, `score` a word or 0..100.
        let meta = |meta: &str| block(&format!("yara: {{condition: x, meta: {meta}}}"));
        assert!(meta("{os: Windows, score: High}").is_empty());
        assert!(meta("{os: [Windows, Linux], score: 0}").is_empty());
        assert!(meta("{os: [MacOS], score: 100}").is_empty());
        assert_eq!(meta("{os: []}"), BTreeSet::from([codes::YARA_OS]));
        assert_eq!(
            meta("{os: [Linux, Windows, Linux]}"),
            BTreeSet::from([codes::YARA_OS])
        );
        assert_eq!(meta("{score: 101}"), BTreeSet::from([codes::YARA_SCORE]));
        assert_eq!(meta("{score: -1}"), BTreeSet::from([codes::YARA_SCORE]));
        assert_eq!(
            meta("{os: [], score: 200}"),
            BTreeSet::from([codes::YARA_OS, codes::YARA_SCORE])
        );
        // A meta that is not a mapping is the schema check's.
        assert!(block("yara: {condition: x, meta: [os]}").is_empty());
    }

    #[test]
    fn block_codes_refuse_an_os_that_is_not_a_known_system() {
        // #4372, harfanglab-1.0 1.21: each system, alone or in a list, is one of three. A value
        // may join several with commas, as HarfangLab reads it (1.33, #4600).
        let meta = |meta: &str| block(&format!("yara: {{condition: x, meta: {meta}}}"));
        for os in [
            "Windows",
            "MacOS",
            "Linux",
            "[Windows, MacOS, Linux]",
            "'Windows,Linux'",
            "'Linux,MacOS,Windows'",
            "['Windows,Linux', MacOS]",
        ] {
            assert!(meta(&format!("{{os: {os}}}")).is_empty(), "{os}");
        }
        for os in [
            "Plan9",
            "''",
            "windows",
            "macOS",
            "LINUX",
            "[Windows, Plan9]",
            "[linux]",
            "'Windows,Plan9'",
            "'Windows, Linux'",
            "'Windows,'",
            "'Windows,Windows'",
            "['Windows,Linux', Linux]",
        ] {
            assert_eq!(
                meta(&format!("{{os: {os}}}")),
                BTreeSet::from([codes::YARA_OS]),
                "{os}"
            );
        }
        // A value that is not a string is the schema check's type error.
        assert!(meta("{os: 3}").is_empty());
    }

    #[test]
    fn the_os_problem_says_what_to_write() {
        assert_eq!(os_problem(&["Windows", "Linux"], false), None);
        assert_eq!(
            os_problem(&[], true).as_deref(),
            Some("meta.os is an empty list")
        );
        assert_eq!(
            os_problem(&["Plan9"], false).as_deref(),
            Some("meta.os \"Plan9\" is not Windows, MacOS or Linux")
        );
        // harfanglab-1.0 1.33 (#4600): the systems a comma-joined value names are each checked.
        assert_eq!(os_problem(&os_systems(["Windows,Linux"]), false), None);
        assert_eq!(
            os_problem(&os_systems(["Windows,Plan9"]), false).as_deref(),
            Some("meta.os \"Plan9\" is not Windows, MacOS or Linux")
        );
        assert_eq!(
            os_problem(&os_systems(["Windows, Linux"]), false).as_deref(),
            Some(
                "meta.os \" Linux\" is not Windows, MacOS or Linux; join several systems with \
                 commas and no blanks, as in Windows,Linux"
            )
        );
        assert_eq!(
            os_problem(&os_systems(["Windows,"]), false).as_deref(),
            Some("meta.os \"\" is not Windows, MacOS or Linux")
        );
        assert_eq!(
            os_problem(&os_systems(["Windows,Linux", "Linux"]), false).as_deref(),
            Some("meta.os names Linux twice")
        );
        assert_eq!(
            os_systems(["MacOS", "Windows,Linux"]),
            ["MacOS", "Windows", "Linux"]
        );
        assert_eq!(os_systems([",Linux"]), ["", "Linux"]);
        assert_eq!(
            os_problem(&["Linux", "Windows", "Linux"], false).as_deref(),
            Some("meta.os names Linux twice")
        );
        assert!(is_known_os("MacOS"));
        assert!(!is_known_os("macos"));
        assert!(!is_known_os(""));
    }

    #[test]
    fn os_is_written_as_deploy_writes_it() {
        assert_eq!(file_context(&["Windows"]), "file.pe");
        assert_eq!(file_context(&["Windows", "Linux"]), "file.pe,file.elf");
        assert_eq!(file_context(&["MacOS", "Plan9"]), "file.macho");
        assert_eq!(file_context(&["Plan9"]), "file");
        assert_eq!(file_context(&[]), "file");
        let contexts = ["memory".to_owned(), "file".to_owned()];
        assert_eq!(
            decomposed_context(&contexts, &["Linux", "Windows"]),
            "memory,file.elf,file.pe"
        );
        let names = |yaml: &str| {
            let document = crate::node::load(yaml).unwrap();
            os_names(document.root_node().unwrap().get("os"))
                .into_iter()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        };
        assert_eq!(names("os: Linux"), ["Linux"]);
        assert_eq!(names("os: 'Windows,Linux'"), ["Windows", "Linux"]);
        assert_eq!(
            names("os: [MacOS, 'Linux,Windows']"),
            ["MacOS", "Linux", "Windows"]
        );
        assert_eq!(names("os: [Windows, 3, MacOS]"), ["Windows", "MacOS"]);
        assert!(names("os: 3").is_empty());
        assert!(names("other: 3").is_empty());
    }

    #[test]
    fn rule_names_and_texts_follow_deploy() {
        assert_eq!(derived_rule_name("Cmd String-Exec"), "cmd_string_exec");
        assert_eq!(derived_rule_name("2024 Loader"), "rule_2024_loader");
        assert_eq!(derived_rule_name("a/b"), "a_b");
        assert!(
            rule_name_problem("Condition", UUID)
                .unwrap()
                .contains("\"condition\"")
        );
        assert!(
            rule_name_problem("Détection", UUID)
                .unwrap()
                .contains("\"é\"")
        );
        assert!(rule_name_problem(&"a".repeat(128), UUID).is_none());
        assert!(
            rule_name_problem(&"a".repeat(129), UUID)
                .unwrap()
                .contains("129")
        );
        assert_eq!(deployed_signature("a\r\nb\rc"), "a\nb\nc\n");
        assert_eq!(deployed_signature("a\n\n"), "a\n\n");
        assert!(context_accepted("file.pe,memory"));
        assert!(!context_accepted("file, memory"));
        let contexts = ["file".to_owned(), "memory".to_owned()];
        assert_eq!(decomposed_context(&contexts, &["Linux"]), "file.elf,memory");
        assert_eq!(decomposed_context(&contexts, &["Plan9"]), "file,memory");
    }

    #[test]
    fn advisories_name_each_non_private_rule() {
        let found = advisories(
            "private rule p { condition: true }\nrule a { meta: context = \"disk\" condition: p }\n\
             rule b { condition: p }\nrule c {\n  meta:\n    context = 1\n  condition: p\n}",
        );
        let codes: Vec<(&str, &str)> = found
            .iter()
            .map(|advisory| (advisory.code, advisory.rule.as_str()))
            .collect();
        assert_eq!(
            codes,
            [
                ("harfanglab_yara_context", "a"),
                ("yara_meta_missing", "b"),
                ("harfanglab_yara_context", "c")
            ]
        );
        assert!(
            found[2].message.contains("context to 1, not a string"),
            "{}",
            found[2].message
        );
    }

    #[test]
    fn blank_spaces_comments_strings_and_regexps_as_libyara_reads_them() {
        // #1614: each form, its escapes and where it ends, byte for byte.
        for (text, blanked) in [
            ("a \"b\\\"c\" d", "a \"    \" d"),
            ("x /a\\/b/ y", "x /    / y"),
            ("ab // c\nd", "ab     \nd"),
            ("a /* x\ny */ b", "a     \n     b"),
            ("a /* x", "a     "),
            ("\"ab\ncd\"", "\"  \ncd\""),
            ("x /ab\nc", "x /  \nc"),
            ("a /", "a /"),
            ("\"a\\", "\"  "),
            ("s \"é\" t", "s \"  \" t"),
            ("/* a */\"b\"//c", "       \" \"   "),
            ("rule a { condition: true }", "rule a { condition: true }"),
        ] {
            assert_eq!(blank(text), blanked, "{text:?}");
        }
    }

    #[test]
    fn keywords_start_only_after_a_non_word_character() {
        // #1614: `rule` inside `$rule`, `my_rule`, `#rule`, `@rule` and
        // `!rule` is no rule; after a space, a brace or nothing it is.
        for text in [
            "$rule", "my_rule", "#rule", "@rule", "!rule", "xrule", "1rule",
        ] {
            assert!(!starts_word(text, text.len() - 4), "{text}");
        }
        for text in ["rule", " rule", "{rule", "\nrule"] {
            assert!(starts_word(text, text.len() - 4), "{text}");
        }
        assert!(!starts_word("é", 1));
    }

    #[test]
    fn the_context_value_runs_to_its_closing_quote() {
        // #1614: an escaped quote is in the value; an unclosed one ends at
        // the line.
        let escaped = advisories("rule a { meta: context = \"di\\\"sk\" condition: true }");
        assert_eq!(escaped.len(), 1, "{escaped:?}");
        assert!(
            escaped[0]
                .message
                .starts_with("YARA rule \"a\" sets meta context \"di"),
            "{}",
            escaped[0].message
        );
        assert!(
            escaped[0].message.contains("sk\";"),
            "{}",
            escaped[0].message
        );
        let unclosed = advisories("rule b { meta: context = \"disk\n condition: true }");
        assert_eq!(unclosed.len(), 1, "{unclosed:?}");
        assert!(
            unclosed[0].message.contains("context \"disk\";"),
            "{}",
            unclosed[0].message
        );
        assert!(advisories("rule c { meta: context = \"file.pe\" condition: true }").is_empty());
        // A value left open at the end of the text ends there.
        let at_end = advisories("rule d { meta: context = \"disk");
        assert_eq!(at_end.len(), 1, "{at_end:?}");
        assert!(
            at_end[0].message.contains("context \"disk\";"),
            "{}",
            at_end[0].message
        );
    }

    #[test]
    fn the_decomposed_context_is_read_as_deploy_writes_it() {
        // #1614: an empty list, a list deploy turns into an accepted value,
        // one it turns into a refused one, and values it does not read.
        let advisory = |yaml: &str, os: &[&str]| {
            let document = crate::node::load(yaml).unwrap();
            decomposed_advisory(document.root_node().unwrap(), os)
        };
        let (code, message) = advisory("[]", &[]).unwrap();
        assert_eq!(code, "yara_meta_missing");
        assert!(message.starts_with("meta.context is empty"), "{message}");
        assert_eq!(advisory("[file, memory]", &["Windows"]), None);
        assert_eq!(advisory("[file]", &["Windows", "Linux"]), None);
        let (code, message) = advisory("[disk]", &["Windows"]).unwrap();
        assert_eq!(code, "harfanglab_yara_context");
        assert!(
            message.starts_with("meta.context deploys as context \"disk\"; HarfangLab expects "),
            "{message}"
        );
        assert_eq!(advisory("file", &[]), None);
        assert_eq!(advisory("[file, 1]", &[]), None);
    }

    #[test]
    fn multi_byte_text_around_the_context_is_read_whole() {
        // #1946: comments, strings and values with multi-byte characters
        // never put an offset inside a character.
        let signature = "rule a { meta: d = \"é // 😀 /* x */\" // é\n /* 😀 */ context = \"😀\" condition: true }";
        let found = advisories(signature);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].code, "harfanglab_yara_context");
        assert!(found[0].message.contains("\"😀\""), "{}", found[0].message);
        let unquoted = advisories("rule b { meta: context = é😀 condition: true }");
        assert_eq!(unquoted.len(), 1, "{unquoted:?}");
        assert_eq!(
            advisories("// é\nrule c { meta: context = \"\\é\" }").len(),
            1
        );
    }

    #[test]
    fn yara_names_are_identifiers() {
        assert_eq!(
            yara_name("HarfangLab YARA-Loader", UUID),
            "harfanglab_yara_loader"
        );
        assert_eq!(yara_name("3 Rule: x", UUID), "rule_3_rule__x");
    }

    const UUID: &str = "0a1b2c3d-0000-4000-8000-000000000001";

    /// An identifier YARA accepts: `[a-z_][a-z0-9_]*`.
    fn is_identifier(text: &str) -> bool {
        text.starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
            && text
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
    }

    /// #2952: a name with a character outside ASCII, an empty name, and a
    /// name of punctuation alone give an identifier YARA accepts, and two
    /// rules whose names differ in such a character do not share one.
    #[test]
    fn yara_names_are_ascii_never_empty_and_apart() {
        for name in ["é", "", "!!!", "日本語", "Détection été", "_", "123", "1é"] {
            let identifier = yara_name(name, UUID);
            assert!(is_identifier(&identifier), "{name:?} gave {identifier:?}");
        }
        assert_eq!(yara_name("", UUID), "rule_0a1b2c3d");
        assert_eq!(yara_name("é", UUID), "_0a1b2c3d");
        assert_eq!(yara_name("Détection", UUID), "d_tection_0a1b2c3d");
        let other = "0f0f0f0f-0000-4000-8000-000000000002";
        assert_ne!(yara_name("é", UUID), yara_name("è", other));
        // A keyword is no rule name; a malformed UUID gives no capital.
        assert_eq!(yara_name("rule", UUID), "rule_0a1b2c3d");
        assert_eq!(yara_name("Condition", UUID), "condition_0a1b2c3d");
        assert_eq!(yara_name("rules", UUID), "rules");
        assert_eq!(yara_name("é", "NOT-A-UUID"), "_ad");
        // A rule without a UUID still gets an identifier.
        assert_eq!(yara_name("", ""), "rule");
        assert_eq!(yara_name("é", ""), "_");
    }
}
