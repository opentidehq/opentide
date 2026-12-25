//! Editor features over a YARA signature, in byte offsets: symbols, folding,
//! definitions, references and rename of strings and rules, hover,
//! completion and signature help. Strings and rules come from the AST;
//! module chains (`pe.sections[0].name`) are read from the text around the
//! cursor, so they work in a rule that does not parse yet.

use crate::catalog::{Catalog, Kind, Member, leaf_name};
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};
use std::collections::BTreeSet;
use yara_x_parser::ast::{
    AST, Expr, Iterable, MatchAnchor, OfItems, PatternSet, Rule, RuleFlags, WithSpan,
};

pub type Span = (usize, usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolKind {
    Rule,
    String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub kind: SymbolKind,
    /// The whole definition: a rule from its name to its condition, a
    /// string's identifier.
    pub span: Span,
    /// The name itself.
    pub selection: Span,
    pub detail: Option<String>,
    /// The rule a string belongs to.
    pub parent: Option<String>,
}

/// A string identifier written somewhere: `$a`, `#a`, `@a`, `!a`, or a set
/// item `$a` / `$a*`.
#[derive(Debug, Clone)]
struct StringUse {
    /// The name without its sigil (`a`).
    name: String,
    /// The identifier, sigil included.
    span: Span,
    wildcard: bool,
    definition: bool,
    /// Where a definition ends (its value and modifiers); 0 for a use.
    end: usize,
}

struct RuleInfo {
    name: String,
    name_span: Span,
    /// From the rule's name to the end of its condition.
    span: Span,
    strings: Vec<StringUse>,
    /// Rule names its condition uses: `(name, span)`.
    rule_refs: Vec<(String, Span)>,
    detail: String,
}

fn span_of(s: &yara_x_parser::Span) -> Span {
    (s.start(), s.end())
}

fn rules(source: &str) -> Vec<RuleInfo> {
    rules_of(&crate::ast(source))
}

fn rules_of(ast: &AST<'_>) -> Vec<RuleInfo> {
    ast.rules().map(|r| rule_info(r)).collect()
}

fn rule_info(rule: &Rule) -> RuleInfo {
    let name_span = span_of(&rule.identifier.span());
    let mut info = RuleInfo {
        name: rule.identifier.name.to_string(),
        name_span,
        span: (name_span.0, rule.condition.span().end()),
        strings: Vec::new(),
        rule_refs: Vec::new(),
        detail: {
            let mut d = String::new();
            if rule.flags.contains(RuleFlags::Global) {
                d.push_str("global ");
            }
            if rule.flags.contains(RuleFlags::Private) {
                d.push_str("private ");
            }
            d.push_str("rule");
            if let Some(tags) = &rule.tags {
                d.push_str(" : ");
                d.push_str(&tags.iter().map(|t| t.name).collect::<Vec<_>>().join(" "));
            }
            d
        },
    };
    for pattern in rule.patterns.iter().flatten() {
        let ident = pattern.identifier();
        info.strings.push(StringUse {
            name: unsigiled(ident.name).to_string(),
            span: span_of(&ident.span()),
            wildcard: false,
            definition: true,
            end: span_of(&pattern.span()).1,
        });
    }
    walk(&rule.condition, &mut info);
    info
}

/// A string's name without its sigil: `$a`, `#a`, `@a` and `!a` are `a`.
/// The parser's identifiers always have one; a name without fails a debug
/// assertion and is kept whole.
pub(crate) fn unsigiled(name: &str) -> &str {
    let bare = name.strip_prefix(['$', '#', '@', '!']);
    debug_assert!(bare.is_some(), "{name:?} has no sigil");
    bare.unwrap_or(name)
}

fn string_use(name: &str, span: Span) -> StringUse {
    StringUse {
        name: unsigiled(name).to_string(),
        span,
        wildcard: false,
        definition: false,
        end: 0,
    }
}

fn pattern_set(set: &PatternSet, info: &mut RuleInfo) {
    if let PatternSet::Set(items) = set {
        for item in items {
            info.strings.push(StringUse {
                name: item.identifier.trim_start_matches('$').to_string(),
                span: span_of(&item.span()),
                wildcard: item.wildcard,
                definition: false,
                end: 0,
            });
        }
    }
}

fn walk(e: &Expr, info: &mut RuleInfo) {
    match e {
        Expr::PatternMatch(m) => {
            info.strings
                .push(string_use(m.identifier.name, span_of(&m.identifier.span())));
            match &m.anchor {
                Some(MatchAnchor::At(a)) => walk(&a.expr, info),
                Some(MatchAnchor::In(i)) => {
                    walk(&i.range.lower_bound, info);
                    walk(&i.range.upper_bound, info);
                }
                None => {}
            }
        }
        Expr::PatternCount(c) => {
            info.strings
                .push(string_use(c.identifier.name, span_of(&c.identifier.span())));
            if let Some(r) = &c.range {
                walk(&r.lower_bound, info);
                walk(&r.upper_bound, info);
            }
        }
        Expr::PatternOffset(p) | Expr::PatternLength(p) => {
            info.strings
                .push(string_use(p.identifier.name, span_of(&p.identifier.span())));
            if let Some(i) = &p.index {
                walk(i, info);
            }
        }
        Expr::Ident(i) => info
            .rule_refs
            .push((i.name.to_string(), span_of(&i.span()))),
        Expr::FieldAccess(_) | Expr::FuncCall(_) | Expr::Lookup(_) => {
            // Module chains: their first identifier is a module, or a loop
            // variable; neither is a rule.
            for child in e.children() {
                if !matches!(child, Expr::Ident(_)) {
                    walk(child, info);
                }
            }
        }
        Expr::Of(of) => {
            match &of.items {
                OfItems::PatternSet(set) => pattern_set(set, info),
                OfItems::BoolExprTuple(items) => items.iter().for_each(|i| walk(i, info)),
            }
            match &of.anchor {
                Some(MatchAnchor::At(a)) => walk(&a.expr, info),
                Some(MatchAnchor::In(i)) => {
                    walk(&i.range.lower_bound, info);
                    walk(&i.range.upper_bound, info);
                }
                None => {}
            }
        }
        Expr::ForOf(f) => {
            pattern_set(&f.pattern_set, info);
            walk(&f.body, info);
        }
        Expr::ForIn(f) => {
            if let Iterable::Range(r) = &f.iterable {
                walk(&r.lower_bound, info);
                walk(&r.upper_bound, info);
            }
            walk(&f.body, info);
        }
        other => other.children().for_each(|c| walk(c, info)),
    }
}

/// Rules and their strings.
pub fn symbols(source: &str) -> Vec<Symbol> {
    symbols_of(source, &crate::ast(source))
}

/// [`symbols`] on `source`'s AST.
pub(crate) fn symbols_of(source: &str, ast: &AST<'_>) -> Vec<Symbol> {
    let rules = rules_of(ast);
    let definitions = || {
        rules
            .iter()
            .flat_map(|r| r.strings.iter().filter(|s| s.definition))
            .map(|s| (s.span.0, s.end))
    };
    let mut details = StringDetails::new(source, definitions().count(), definitions());
    let mut out = Vec::new();
    for rule in &rules {
        out.push(Symbol {
            name: rule.name.clone(),
            kind: SymbolKind::Rule,
            span: rule.span,
            selection: rule.name_span,
            detail: Some(rule.detail.clone()),
            parent: None,
        });
        for s in rule.strings.iter().filter(|s| s.definition) {
            out.push(Symbol {
                name: format!("${}", s.name),
                kind: SymbolKind::String,
                span: s.span,
                selection: s.span,
                detail: details.next().flatten(),
                parent: Some(rule.name.clone()),
            });
        }
    }
    out
}

fn line_at(source: &str, offset: usize) -> Option<&str> {
    // The callers' offsets start a word or a definition: char boundaries.
    let split = source.split_at_checked(offset);
    debug_assert!(split.is_some(), "{offset} in {} bytes", source.len());
    let (before, after) = split?;
    let start = before.rfind('\n').map_or(0, |i| i + 1);
    let end = after.find('\n').map_or(source.len(), |i| offset + i);
    source.get(start..end)
}

/// The outline's detail of each string definition, in order: its line,
/// trimmed, or where the line defines several strings, its own definition
/// (its identifier, value and modifiers): not the condition or the next
/// rule after it. A search back and forth from each
/// string, and a copy of its whole line, made n strings on one line O(n²) in
/// time and memory (16,000 took 7 GB): past a few strings, the lines' ends
/// come from one table of line starts.
struct StringDetails<'a, I: Iterator<Item = (usize, usize)>> {
    source: &'a str,
    starts: std::iter::Peekable<I>,
    /// Line starts, for a document of many definitions; empty for a few.
    table: Vec<usize>,
    /// The line of the previous definition, `(start, end)`.
    previous: Option<(usize, usize)>,
}

impl<'a, I: Iterator<Item = (usize, usize)>> StringDetails<'a, I> {
    /// A document of at most this many definitions searches each line's
    /// ends, as a table costs more.
    const SEARCHED: usize = 8;

    fn new(source: &'a str, count: usize, starts: I) -> Self {
        let table = if count > Self::SEARCHED {
            std::iter::once(0)
                .chain(source.match_indices('\n').map(|(i, _)| i + 1))
                .collect()
        } else {
            Vec::new()
        };
        Self {
            source,
            starts: starts.peekable(),
            table,
            previous: None,
        }
    }

    /// The line around `offset`, without its `\n`.
    fn line(&self, offset: usize) -> (usize, usize) {
        if self.table.is_empty() {
            // In bytes: a `\n` is one, and the line's ends are next to one.
            let bytes = self.source.as_bytes();
            let start = bytes[..offset]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |i| i + 1);
            let end = bytes[offset..]
                .iter()
                .position(|&b| b == b'\n')
                .map_or(bytes.len(), |i| offset + i);
            return (start, end);
        }
        let line = self.table.partition_point(|&s| s <= offset) - 1;
        let end = self
            .table
            .get(line + 1)
            .map_or(self.source.len(), |&next| next - 1);
        (self.table[line], end)
    }
}

impl<I: Iterator<Item = (usize, usize)>> Iterator for StringDetails<'_, I> {
    type Item = Option<String>;

    fn next(&mut self) -> Option<Self::Item> {
        let (at, end) = self.starts.next()?;
        let line = self.line(at);
        let shared_before = self.previous == Some(line);
        let next_here = self
            .starts
            .peek()
            .is_some_and(|&(next, _)| next < line.1 && next >= line.0);
        self.previous = Some(line);
        let (from, to) = if (shared_before || next_here) && end > at {
            (at, end)
        } else {
            line
        };
        Some(
            self.source
                .get(from..to)
                .map(|text| text.trim().to_string()),
        )
    }
}

/// What sits at `offset`: a string of a rule, or a rule.
enum Target {
    String { rule: usize, name: String },
    Rule { name: String },
}

fn contains(span: Span, offset: usize) -> bool {
    offset >= span.0 && offset <= span.1
}

fn target(rules: &[RuleInfo], offset: usize) -> Option<Target> {
    for (i, rule) in rules.iter().enumerate() {
        if contains(rule.name_span, offset) {
            return Some(Target::Rule {
                name: rule.name.clone(),
            });
        }
        if let Some(s) = rule.strings.iter().find(|s| contains(s.span, offset)) {
            if s.name.is_empty() {
                return None;
            }
            return Some(Target::String {
                rule: i,
                name: s.name.clone(),
            });
        }
        if let Some((name, _)) = rule.rule_refs.iter().find(|(_, s)| contains(*s, offset))
            && rules.iter().any(|r| r.name == *name)
        {
            return Some(Target::Rule { name: name.clone() });
        }
    }
    None
}

/// The definition of the string or rule at `offset`.
pub fn definition(source: &str, offset: usize) -> Option<Span> {
    let rules = rules(source);
    match target(&rules, offset)? {
        Target::String { rule, name } => rules[rule]
            .strings
            .iter()
            .find(|s| s.definition && s.name == name)
            .map(|s| s.span),
        Target::Rule { name } => rules.iter().find(|r| r.name == name).map(|r| r.name_span),
    }
}

/// Every place the string or rule at `offset` is written, its definition
/// first when `with_definition`. A wildcard set item (`$a*`) that covers the
/// string counts.
pub fn references(source: &str, offset: usize, with_definition: bool) -> Vec<Span> {
    let rules = rules(source);
    let mut out = Vec::new();
    match target(&rules, offset) {
        Some(Target::String { rule, name }) => {
            for s in &rules[rule].strings {
                let hit = if s.wildcard {
                    name.starts_with(&s.name)
                } else {
                    s.name == name
                };
                if hit && (with_definition || !s.definition) {
                    out.push(s.span);
                }
            }
        }
        Some(Target::Rule { name }) => {
            for rule in &rules {
                if rule.name == name && with_definition {
                    out.push(rule.name_span);
                }
                out.extend(
                    rule.rule_refs
                        .iter()
                        .filter(|(n, _)| *n == name)
                        .map(|(_, s)| *s),
                );
            }
        }
        None => {}
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Why a rename is refused ([`rename`]). The `Display` text is the message
/// an editor shows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RenameError {
    /// The offset is not on a string identifier (`$name`).
    NotAString,
    /// The new name has characters a string identifier cannot hold.
    NotAnIdentifier {
        /// The new name, without its sigil.
        name: String,
    },
    /// The rule already defines a string of that name.
    AlreadyDefined {
        /// The new name, without its sigil.
        name: String,
    },
    /// A wildcard (`$a*`) matches the string now and would not match it
    /// under its new name.
    LeavesWildcard {
        /// The wildcard's prefix.
        wildcard: String,
        /// The string's current name.
        name: String,
        /// The new name.
        new: String,
    },
}

impl std::fmt::Display for RenameError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAString => f.write_str("only a string identifier (`$name`) can be renamed"),
            Self::NotAnIdentifier { name } => write!(
                f,
                "`${name}` is not a string identifier: use letters, digits and `_`"
            ),
            Self::AlreadyDefined { name } => write!(f, "the rule already has a string `${name}`"),
            Self::LeavesWildcard {
                wildcard,
                name,
                new,
            } => write!(
                f,
                "`${wildcard}*` matches `${name}` and would not match `${new}`"
            ),
        }
    }
}

impl std::error::Error for RenameError {}

/// The edits that rename the string at `offset` to `new_name` (with or
/// without its `$`): each identifier keeps its sigil. A [`RenameError`]
/// explains a rename that is refused.
pub fn rename(
    source: &str,
    offset: usize,
    new_name: &str,
) -> Result<Vec<(Span, String)>, RenameError> {
    let rules = rules(source);
    let Some(Target::String { rule, name }) = target(&rules, offset) else {
        return Err(RenameError::NotAString);
    };
    let new = new_name.trim_start_matches(['$', '#', '@', '!']);
    if new.is_empty() || !new.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(RenameError::NotAnIdentifier {
            name: new.to_owned(),
        });
    }
    let rule = &rules[rule];
    if rule.strings.iter().any(|s| s.definition && s.name == new) {
        return Err(RenameError::AlreadyDefined {
            name: new.to_owned(),
        });
    }
    let mut edits = Vec::new();
    for s in &rule.strings {
        if s.wildcard {
            if name.starts_with(&s.name) && !new.starts_with(&s.name) {
                return Err(RenameError::LeavesWildcard {
                    wildcard: s.name.clone(),
                    name: name.clone(),
                    new: new.to_owned(),
                });
            }
            continue;
        }
        if s.name == name {
            // Keep the sigil: `$`, `#`, `@` or `!`.
            edits.push(((s.span.0 + 1, s.span.1), new.to_string()));
        }
    }
    Ok(edits)
}

/// Fold ranges as byte spans: each rule, each section, and each multi-line
/// hex string or comment.
pub fn folding(source: &str) -> Vec<Span> {
    crate::cst::folding(source)
}

// --- Module chains ---

/// The dotted chain ending at `offset` (`pe.sections[0].na`), as the text
/// before the cursor, and where it starts.
fn chain_before(source: &str, offset: usize) -> (usize, &str) {
    let bytes = source.as_bytes();
    let mut i = offset.min(source.len());
    let mut depth = 0i32;
    while i > 0 {
        let c = bytes[i - 1];
        match c {
            b']' => depth += 1,
            b'[' if depth > 0 => depth -= 1,
            b'[' => break,
            _ if depth > 0 => {}
            c if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' => {}
            _ => break,
        }
        i -= 1;
    }
    // `i` follows a whole character (the walk stops after a byte no chain
    // holds, or a `[`), and the callers' offsets are char boundaries.
    let chain = source.get(i..offset.min(source.len()));
    debug_assert!(chain.is_some(), "{i}..{offset} in {} bytes", source.len());
    (i, chain.unwrap_or_default())
}

/// `pe.sections[0].name` -> (`pe`, `sections[].name`).
fn chain_path(chain: &str) -> Option<(String, String)> {
    let mut parts = Vec::new();
    let mut depth = 0;
    let mut current = String::new();
    for c in chain.chars() {
        match c {
            '[' => {
                depth += 1;
                if depth == 1 {
                    current.push_str("[]");
                }
            }
            ']' => depth -= 1,
            '.' if depth == 0 => parts.push(std::mem::take(&mut current)),
            c if depth == 0 => current.push(c),
            _ => {}
        }
    }
    parts.push(current);
    let module = parts.first()?.clone();
    Some((module, parts[1..].join(".")))
}

/// The member path for a chain written with indexes: `[]` may be a
/// dictionary's `{}` in the catalogue.
fn resolve<'c>(catalog: &'c Catalog, module: &str, path: &str) -> Option<&'c Member> {
    catalog
        .member(module, path)
        .or_else(|| catalog.member(module, &path.replace("[]", "{}")))
        .or_else(|| {
            // Mixed arrays and dictionaries along the path.
            let segments: Vec<&str> = path.split('.').collect();
            let mut built = String::new();
            for (i, seg) in segments.iter().enumerate() {
                if i > 0 {
                    built.push('.');
                }
                let plain = seg.trim_end_matches("[]");
                built.push_str(plain);
                if seg.ends_with("[]") {
                    let as_dict = format!("{built}{{}}");
                    if catalog
                        .member(module, &built)
                        .is_some_and(|m| m.kind == Kind::Dict)
                    {
                        built = as_dict;
                    } else {
                        built.push_str("[]");
                    }
                }
            }
            catalog.member(module, &built)
        })
}

fn kind_name(m: &Member) -> String {
    match (m.kind, m.element) {
        (Kind::Array, Some(e)) => format!("array of {}", kind_word(e)),
        (Kind::Dict, Some(e)) => format!("dictionary of {}", kind_word(e)),
        (k, _) => kind_word(k).to_string(),
    }
}

fn kind_word(k: Kind) -> &'static str {
    match k {
        Kind::Integer => "integer",
        Kind::Float => "float",
        Kind::String => "string",
        Kind::Boolean => "boolean",
        Kind::Regexp => "regexp",
        Kind::Struct => "structure",
        Kind::Array => "array",
        Kind::Dict => "dictionary",
        Kind::Function => "function",
    }
}

fn arg_names(args: &str) -> Vec<&'static str> {
    args.chars()
        .map(|c| match c {
            'i' => "integer",
            'f' => "float",
            's' => "string",
            'r' => "regexp",
            'b' => "boolean",
            _ => "?",
        })
        .collect()
}

fn member_hover(module: &str, m: &Member) -> String {
    let shown = format!(
        "{module}.{}",
        m.path.replace("[]", "[i]").replace("{}", "[key]")
    );
    let mut out = if m.kind == Kind::Function {
        let sigs: Vec<String> = m
            .overloads
            .iter()
            .map(|o| {
                format!(
                    "{}({}) -> {}",
                    leaf_name(&m.path),
                    arg_names(&o.args).join(", "),
                    o.ret
                )
            })
            .collect();
        format!("```yara\n{}\n```\n\n`{shown}`: function", sigs.join("\n"))
    } else {
        format!("`{shown}`: {}", kind_name(m))
    };
    let doc = m
        .doc
        .as_deref()
        .or_else(|| m.overloads.iter().find_map(|o| o.doc.as_deref()));
    if let Some(doc) = doc {
        out.push_str("\n\n");
        out.push_str(doc);
    }
    out
}

/// Short notes on the words libyara builds in.
const BUILTINS: &[(&str, &str)] = &[
    (
        "filesize",
        "`filesize`: the size of the scanned file, in bytes. Undefined when scanning process memory.",
    ),
    (
        "entrypoint",
        "`entrypoint`: deprecated in libyara and refused by YARA-X (`yara_entrypoint_deprecated`). Use `pe.entry_point` or `elf.entry_point`.",
    ),
    ("them", "`them`: every string of the rule."),
    ("all", "`all`: every item of the set."),
    ("any", "`any`: at least one item of the set."),
    ("none", "`none`: no item of the set."),
    ("defined", "`defined x`: true when `x` is not undefined."),
    ("matches", "`string matches /regexp/`"),
    (
        "contains",
        "`string contains string`; `icontains` ignores case.",
    ),
    (
        "startswith",
        "`string startswith string`; `istartswith` ignores case.",
    ),
    (
        "endswith",
        "`string endswith string`; `iendswith` ignores case.",
    ),
    ("iequals", "`string iequals string`: equal, ignoring case."),
    ("at", "`$a at offset`: the string matches at that offset."),
    (
        "in",
        "`$a in (start..end)`: the string matches in that range.",
    ),
    (
        "of",
        "`quantifier of (set)`: how many strings or rules of the set match.",
    ),
    (
        "for",
        "`for quantifier of (set) : ( … )`, `for quantifier x in iterable : ( … )`",
    ),
    ("nocase", "`nocase`: match ignoring case."),
    (
        "wide",
        "`wide`: match the string encoded as two bytes per character.",
    ),
    (
        "ascii",
        "`ascii`: match the string as written (the default without `wide`).",
    ),
    (
        "fullword",
        "`fullword`: match only delimited by non-alphanumeric characters.",
    ),
    (
        "private",
        "`private`: a private rule or string is not reported on its own.",
    ),
    (
        "global",
        "`global`: a global rule must match for any rule of the namespace to match.",
    ),
    (
        "xor",
        "`xor`, `xor(n)`, `xor(a-b)`: match the string xored with each one-byte key.",
    ),
    (
        "base64",
        "`base64`, `base64(\"alphabet\")`: match the base64 encodings of the string.",
    ),
    ("base64wide", "`base64wide`: `base64`, then `wide`."),
];

const KEYWORDS: &[&str] = &[
    "and",
    "or",
    "not",
    "defined",
    "all",
    "any",
    "none",
    "of",
    "them",
    "for",
    "in",
    "at",
    "filesize",
    "entrypoint",
    "matches",
    "contains",
    "icontains",
    "startswith",
    "istartswith",
    "endswith",
    "iendswith",
    "iequals",
    "true",
    "false",
];

const INTEGER_READERS: &[&str] = &[
    "int8", "int16", "int32", "uint8", "uint16", "uint32", "int8be", "int16be", "int32be",
    "uint8be", "uint16be", "uint32be",
];

fn word_at(source: &str, offset: usize) -> (usize, &str) {
    let bytes = source.as_bytes();
    let mut start = offset.min(source.len());
    while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        start -= 1;
    }
    let mut end = offset.min(source.len());
    while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
        end += 1;
    }
    // Runs of ASCII name bytes around a char boundary (the callers').
    let word = source.get(start..end);
    debug_assert!(word.is_some(), "{start}..{end} in {} bytes", source.len());
    (start, word.unwrap_or_default())
}

/// Hover at `offset`: a module member, a module, a string, a rule, or a
/// built-in word.
pub fn hover(source: &str, offset: usize) -> Option<String> {
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset.min(source.len())) {
        return None;
    }
    let catalog = Catalog::cached();
    let (start, word) = word_at(source, offset);
    if word.is_empty() {
        return None;
    }
    // `import "pe"`.
    if catalog.known_modules.contains(word)
        && crate::cst::imports(source)
            .iter()
            .any(|string| (string.span().start()..string.span().end()).contains(&start))
    {
        return Some(module_hover(word));
    }
    // A module chain up to the end of this word.
    let end = start + word.len();
    let (chain_start, chain) = chain_before(source, end);
    if chain.contains('.')
        && let Some((module, path)) = chain_path(chain)
        && catalog.known_modules.contains(&module)
    {
        if start == chain_start {
            return Some(module_hover(&module));
        }
        if let Some(m) = resolve(catalog, &module, &path) {
            return Some(member_hover(&module, m));
        }
    }
    let sigil = start
        .checked_sub(1)
        .and_then(|i| source.as_bytes().get(i))
        .copied();
    let rules = rules(source);
    if let Some(Target::String { rule, name }) = target(
        &rules,
        if matches!(sigil, Some(b'$' | b'#' | b'@' | b'!')) {
            start - 1
        } else {
            start
        },
    ) {
        let r = &rules[rule];
        let def = r.strings.iter().find(|s| s.definition && s.name == name)?;
        let text = line_at(source, def.span.0).unwrap_or("").trim();
        let what = match sigil {
            Some(b'#') => "the number of matches of",
            Some(b'@') => "the offset of a match of",
            Some(b'!') => "the length of a match of",
            _ => "the string",
        };
        return Some(format!(
            "{what} `${name}` in rule `{}`\n\n```yara\n{text}\n```",
            r.name
        ));
    }
    if let Some(r) = rules.iter().find(|r| r.name == word) {
        return Some(format!("```yara\n{} {}\n```", r.detail, r.name));
    }
    if catalog.known_modules.contains(word) {
        return Some(module_hover(word));
    }
    if INTEGER_READERS.contains(&word) {
        let bytes = word
            .trim_start_matches('u')
            .trim_start_matches("int")
            .trim_end_matches("be");
        return Some(format!(
            "`{word}(offset)`: the {}{bytes}-bit integer at `offset` of the file, {}.",
            if word.starts_with('u') {
                "unsigned "
            } else {
                "signed "
            },
            if word.ends_with("be") {
                "big-endian"
            } else {
                "little-endian"
            }
        ));
    }
    BUILTINS
        .iter()
        .find(|(w, _)| *w == word)
        .map(|(_, d)| d.to_string())
}

fn module_hover(module: &str) -> String {
    let catalog = Catalog::cached();
    let count = catalog.children(module, "").count();
    format!("YARA module `{module}`: {count} top-level members. Needs `import \"{module}\"`.")
}

// --- Completion ---

fn item(
    label: &str,
    kind: CompletionKind,
    detail: Option<String>,
    doc: Option<String>,
) -> CompletionItem {
    let mut i = CompletionItem::new(label, kind);
    i.detail = detail;
    i.documentation = doc;
    i
}

fn imported(source: &str) -> BTreeSet<String> {
    crate::cst::imports(source)
        .iter()
        .map(|string| string.text().trim_matches('"').to_string())
        .filter(|module| !module.is_empty())
        .collect()
}

/// Whether `offset` is where an import's module is written: after the keyword
/// and on its line, with nothing between them but an opening quote and part of
/// a name. After the closing quote the import is over, and what follows on the
/// line is not one (#4692).
fn in_import(source: &str, offset: usize) -> bool {
    let Some((_, end)) = crate::cst::last_import(source, offset) else {
        return false;
    };
    let typed = source.get(end..offset).unwrap_or_default();
    let typed = typed.trim_start_matches([' ', '\t']);
    typed
        .strip_prefix('"')
        .unwrap_or(typed)
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The text of the rule being edited at `offset`: from the last `rule` keyword
/// that ends before it to the next one, or to the end of `source`. A keyword
/// the cursor touches is still being typed and starts no rule yet. Before the
/// first rule, the text starts at 0; after a rule's `}`, the rule is still the
/// one being edited. The keywords are the tree's tokens, so a rule that does
/// not parse yet has its own, and `rule` in a name, a comment or a string is
/// none (#4343).
fn rule_at(source: &str, offset: usize) -> Span {
    let mut start = 0;
    for keyword in crate::cst::rule_keywords(source) {
        if keyword.1 >= offset {
            return (start, keyword.0);
        }
        start = keyword.0;
    }
    (start, source.len())
}

/// The strings defined in the rule being edited at `offset` ([`rule_at`]),
/// read from its text so a half-written condition still completes.
fn strings_in_rule(source: &str, offset: usize) -> Vec<String> {
    let (start, end) = rule_at(source, offset);
    // The ends of the text or a token's: char boundaries, in order.
    let region = source.get(start..end);
    debug_assert!(region.is_some(), "{start}..{end} in {}", source.len());
    let mut out = Vec::new();
    for line in region.unwrap_or_default().lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix('$') {
            let is_name = |c: char| c.is_ascii_alphanumeric() || c == '_';
            let after = rest.trim_start_matches(is_name);
            let name: String = rest.chars().take_while(|&c| is_name(c)).collect();
            if after.trim_start().starts_with('=') && !out.contains(&name) {
                out.push(name);
            }
        }
    }
    out
}

/// Completion at `offset`, in a raw file.
pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    completions_for(source, offset, None)
}

/// Completion at `offset` under the profile `dialect` names (`None`: a raw
/// file): a module member the profile's agents lack (`absent_members`), or one
/// under it, is not offered (#4315), as the checker reports it
/// (`yara_unknown_module_member`).
pub fn completions_for(
    source: &str,
    offset: usize,
    dialect: Option<crate::Dialect>,
) -> Vec<CompletionItem> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) completes nothing.
    if !source.is_char_boundary(offset) {
        return Vec::new();
    }
    let catalog = Catalog::cached();
    // `import "`.
    if in_import(source, offset) {
        return catalog
            .known_modules
            .iter()
            .map(|m| {
                item(
                    m,
                    CompletionKind::Module,
                    Some("YARA module".into()),
                    Some(module_hover(m)),
                )
            })
            .collect();
    }
    // `$`, `#`, `@`, `!` and a partial name.
    let (word_start, _) = word_at(source, offset);
    if let Some(&sigil) = word_start
        .checked_sub(1)
        .and_then(|i| source.as_bytes().get(i))
        && matches!(sigil, b'$' | b'#' | b'@' | b'!')
    {
        let s = sigil as char;
        return strings_in_rule(source, offset)
            .into_iter()
            .map(|n| {
                item(
                    &format!("{s}{n}"),
                    CompletionKind::Reference,
                    Some("string".into()),
                    None,
                )
            })
            .collect();
    }
    // A member of a module chain.
    let (_, chain) = chain_before(source, offset);
    if let Some((parent, _)) = chain.rsplit_once('.')
        && let Some((module, path)) = chain_path(parent)
        && catalog.known_modules.contains(&module)
    {
        let parent_path = if path.is_empty() {
            String::new()
        } else if let Some(m) = resolve(catalog, &module, &path) {
            m.path.clone()
        } else if let Some(container) = path.strip_suffix("[]") {
            // An element: `sections[0].` lists `sections[].*`.
            match resolve(catalog, &module, container) {
                Some(m) if m.kind == Kind::Array => format!("{}[]", m.path),
                Some(m) if m.kind == Kind::Dict => format!("{}{{}}", m.path),
                _ => return Vec::new(),
            }
        } else {
            return Vec::new();
        };
        return member_items(catalog, &module, &parent_path, dialect);
    }
    rule_items(source, offset)
}

/// What completes anywhere else in a rule: keywords, readers, the imported
/// modules and the rules above it.
fn rule_items(source: &str, offset: usize) -> Vec<CompletionItem> {
    let mut out: Vec<CompletionItem> = KEYWORDS
        .iter()
        .map(|k| {
            item(
                k,
                CompletionKind::Keyword,
                None,
                BUILTINS
                    .iter()
                    .find(|(w, _)| w == k)
                    .map(|(_, d)| d.to_string()),
            )
        })
        .collect();
    out.extend(INTEGER_READERS.iter().map(|f| {
        item(
            f,
            CompletionKind::Function,
            Some("integer reader".into()),
            None,
        )
    }));
    out.extend(imported(source).into_iter().map(|m| {
        item(
            &m,
            CompletionKind::Module,
            Some("imported module".into()),
            None,
        )
    }));
    let (rule_start, _) = rule_at(source, offset);
    // The rules above the one being edited: a rule cannot reference itself,
    // nor a later one. They are read from the tree `rule_at` read.
    out.extend(
        rules_of(&crate::ast_of_tree(source))
            .into_iter()
            .filter(|r| (..rule_start).contains(&r.name_span.0))
            .map(|r| {
                item(
                    &r.name,
                    CompletionKind::Reference,
                    Some(r.detail.clone()),
                    None,
                )
            }),
    );
    out
}

/// Signature help inside a module function call or an integer reader.
#[expect(
    clippy::cast_possible_truncation,
    reason = "a call has far fewer than 2^32 arguments"
)]
pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    let (i, commas) = crate::cst::open_paren(source, offset)?;
    let (_, chain) = chain_before(source, i);
    let catalog = Catalog::cached();
    let signatures: Vec<SignatureInformation> = if INTEGER_READERS.contains(&chain) {
        vec![SignatureInformation {
            label: format!("{chain}(offset)"),
            documentation: hover(source, i - 1),
            parameters: vec![ParameterInformation {
                label: "offset".into(),
                documentation: Some("integer".into()),
            }],
        }]
    } else {
        let (module, path) = chain_path(chain)?;
        let m = resolve(catalog, &module, &path)?;
        if m.kind != Kind::Function {
            return None;
        }
        m.overloads
            .iter()
            .map(|o| {
                let args = arg_names(&o.args);
                SignatureInformation {
                    label: format!("{}({}) -> {}", leaf_name(&m.path), args.join(", "), o.ret),
                    documentation: o.doc.clone().or_else(|| m.doc.clone()),
                    parameters: args
                        .iter()
                        .map(|a| ParameterInformation {
                            label: a.to_string(),
                            documentation: None,
                        })
                        .collect(),
                }
            })
            .collect()
    };
    if signatures.is_empty() {
        return None;
    }
    let active = signatures
        .iter()
        .position(|s| s.parameters.len() > commas as usize)
        .unwrap_or(0) as u32;
    Some(SignatureHelp {
        signatures,
        active_signature: active,
        active_parameter: commas,
    })
}

/// The members under `parent_path` of `module`, without those the profile
/// `dialect` names lacks.
fn member_items(
    catalog: &Catalog,
    module: &str,
    parent_path: &str,
    dialect: Option<crate::Dialect>,
) -> Vec<CompletionItem> {
    let absent: &[String] = dialect
        .and_then(|d| catalog.profiles.get(d.key()))
        .map_or(&[], |profile| profile.absent_members.as_slice());
    catalog
        .children(module, parent_path)
        .filter(|m| !lacks(absent, module, &m.path))
        .map(|m| {
            let label = leaf_name(&m.path).to_string();
            let kind = if m.kind == Kind::Function {
                CompletionKind::Function
            } else {
                CompletionKind::Property
            };
            item(
                &label,
                kind,
                Some(kind_name(m)),
                Some(member_hover(module, m)),
            )
        })
        .collect()
}

/// Whether `module.path` is one of `absent` or under one of them
/// (`pe.signatures[].certificates[].issuer` under `pe.signatures[].certificates`).
fn lacks(absent: &[String], module: &str, path: &str) -> bool {
    let full = format!("{module}.{path}");
    absent.iter().any(|a| {
        full.strip_prefix(a.as_str())
            .is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '[']))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const SIG: &str = "import \"pe\"\n\nprivate rule mz {\n  condition:\n    uint16(0) == 0x5A4D\n}\n\nrule loader : apt {\n  strings:\n    $cfg = \"CFG!\"\n    $cfg2 = \"CFG2\"\n  condition:\n    mz and #cfg > 1 and @cfg[1] < 100 and any of ($cfg*) and pe.sections[0].name == \".text\" and pe.exports(\"x\")\n}\n";

    fn at(s: &str) -> usize {
        SIG.find(s).unwrap()
    }

    #[test]
    fn symbols_list_rules_and_strings() {
        let names: Vec<String> = symbols(SIG).into_iter().map(|s| s.name).collect();
        assert_eq!(names, ["mz", "loader", "$cfg", "$cfg2"]);
    }

    /// A string's detail is its line, or its part of a line that defines
    /// several; the details of n strings on one line hold the text's bytes
    /// once, not n times: a copy of the whole line for each made 16,000
    /// strings take 7 GB.
    #[test]
    fn string_details_are_their_line_or_their_part_of_it() {
        let src = "rule r {\n  strings:\n    $a = \"x\" ascii // first\n    $b = { 4D 5A } $c = /re/\n  condition:\n    any of them\n}\n";
        let details: Vec<Option<String>> =
            symbols(src).into_iter().skip(1).map(|s| s.detail).collect();
        assert_eq!(
            details,
            [
                Some("$a = \"x\" ascii // first".to_string()),
                Some("$b = { 4D 5A }".to_string()),
                Some("$c = /re/".to_string()),
            ]
        );
        // Rules on one line: each string's own definition, not the
        // condition or the next rule after it.
        let src = "rule a { strings: $x = \"1\" wide condition: $x } rule b { strings: $y = { 4D } condition: $y }";
        let details: Vec<Option<String>> = symbols(src)
            .into_iter()
            .filter(|s| s.parent.is_some())
            .map(|s| s.detail)
            .collect();
        assert_eq!(
            details,
            [
                Some("$x = \"1\" wide".to_string()),
                Some("$y = { 4D }".to_string())
            ]
        );
        for n in [1_000, 2_000] {
            let strings: Vec<String> = (0..n).map(|i| format!("$s{i} = \"x{i}\"")).collect();
            let src = format!(
                "rule r {{ strings: {} condition: any of them }}",
                strings.join(" ")
            );
            let bytes: usize = symbols(&src)
                .iter()
                .filter_map(|s| s.detail.as_ref())
                .map(String::len)
                .sum();
            assert!(
                bytes <= src.len(),
                "{n} strings: {bytes} bytes of details for {}",
                src.len()
            );
        }
    }

    #[test]
    fn definition_and_references_of_a_string() {
        let def = definition(SIG, at("#cfg") + 1).unwrap();
        assert_eq!(SIG.get(def.0..def.1).unwrap(), "$cfg");
        let refs = references(SIG, at("@cfg") + 2, true);
        let texts: Vec<&str> = refs.iter().map(|s| SIG.get(s.0..s.1).unwrap()).collect();
        assert_eq!(texts, ["$cfg", "#cfg", "@cfg", "$cfg*"]);
    }

    #[test]
    fn definition_of_a_rule() {
        let def = definition(SIG, at("mz and") + 1).unwrap();
        assert_eq!(def, (at("mz {"), at("mz {") + 2));
        assert_eq!(references(SIG, at("mz {"), false).len(), 1);
    }

    #[test]
    fn rename_keeps_sigils_and_guards_wildcards() {
        let refused = rename(SIG, at("$cfg2"), "$config2").unwrap_err();
        assert_eq!(
            refused,
            RenameError::LeavesWildcard {
                wildcard: "cfg".into(),
                name: "cfg2".into(),
                new: "config2".into(),
            }
        );
        assert_eq!(
            refused.to_string(),
            "`$cfg*` matches `$cfg2` and would not match `$config2`"
        );
        let edits = rename(SIG, at("$cfg2"), "cfg_extra").unwrap();
        assert_eq!(edits.len(), 1);
        assert_eq!(edits[0].1, "cfg_extra");
        let edits = rename(SIG, at("#cfg"), "cfgx").unwrap();
        let mut out = SIG.to_string();
        for ((s, e), t) in edits.iter().rev() {
            out.replace_range(*s..*e, t);
        }
        assert!(out.contains("$cfgx = ") && out.contains("#cfgx > 1") && out.contains("@cfgx[1]"));
        let taken = rename(SIG, at("$cfg2"), "cfg").unwrap_err();
        assert_eq!(taken, RenameError::AlreadyDefined { name: "cfg".into() });
        assert_eq!(taken.to_string(), "the rule already has a string `$cfg`");
        let nothing = rename(SIG, at("mz {"), "x").unwrap_err();
        assert_eq!(nothing, RenameError::NotAString);
        assert_eq!(
            nothing.to_string(),
            "only a string identifier (`$name`) can be renamed"
        );
        let bad = rename(SIG, at("$cfg2"), "a-b").unwrap_err();
        assert_eq!(bad, RenameError::NotAnIdentifier { name: "a-b".into() });
        assert_eq!(
            bad.to_string(),
            "`$a-b` is not a string identifier: use letters, digits and `_`"
        );
    }

    #[test]
    fn hover_members_strings_and_builtins() {
        let h = hover(SIG, at("name ==") + 1).unwrap();
        assert!(
            h.contains("pe.sections[i].name") && h.contains("string"),
            "{h}"
        );
        let h = hover(SIG, at("exports") + 2).unwrap();
        // YARA-X's overloads and return types (a predicate is boolean).
        assert!(h.contains("exports(string) -> boolean"), "{h}");
        assert!(!h.contains("-> integer"), "{h}");
        let h = hover(SIG, at("#cfg") + 2).unwrap();
        assert!(
            h.contains("number of matches") && h.contains("$cfg = \"CFG!\""),
            "{h}"
        );
        assert!(hover(SIG, at("uint16") + 1).unwrap().contains("16-bit"));
        assert!(
            hover(SIG, at("\"pe\"") + 1)
                .unwrap()
                .contains("YARA module `pe`")
        );
    }

    /// Under HarfangLab, completion offers no member its agents lack, nor one
    /// under it (#4315); a raw file and Bitdefender are offered them all.
    #[test]
    fn completion_leaves_out_what_a_profile_lacks() {
        use crate::Dialect;
        let labels_for = |src: &str, dialect: Option<Dialect>| -> Vec<String> {
            completions_for(src, src.len(), dialect)
                .into_iter()
                .map(|c| c.label)
                .collect()
        };
        let pe = "import \"pe\"\nrule a { condition: pe.";
        let signature = "import \"pe\"\nrule a { condition: pe.signatures[0].";
        let certificate = "import \"pe\"\nrule a { condition: pe.signatures[0].certificates[0].";
        for dialect in [None, Some(Dialect::Bitdefender)] {
            assert!(labels_for(pe, dialect).contains(&"is_signed".to_string()));
            let l = labels_for(signature, dialect);
            for member in ["verified", "signer_info", "certificates", "issuer"] {
                assert!(l.contains(&member.to_string()), "{dialect:?} {member}");
            }
            assert!(labels_for(certificate, dialect).contains(&"issuer".to_string()));
        }
        let hl = Some(Dialect::Harfanglab);
        let l = labels_for(pe, hl);
        assert!(!l.contains(&"is_signed".to_string()), "{l:?}");
        assert!(l.contains(&"is_dll".to_string()), "{l:?}");
        assert!(l.contains(&"signatures".to_string()), "{l:?}");
        let l = labels_for(signature, hl);
        for member in [
            "verified",
            "digest_alg",
            "digest",
            "file_digest",
            "number_of_certificates",
            "certificates",
            "signer_info",
            "number_of_countersignatures",
            "countersignatures",
        ] {
            assert!(!l.contains(&member.to_string()), "{member}: {l:?}");
        }
        for member in ["issuer", "subject", "serial", "thumbprint", "valid_on"] {
            assert!(l.contains(&member.to_string()), "{member}: {l:?}");
        }
        assert_eq!(labels_for(certificate, hl), Vec::<String>::new());
        // A member's kind: a function is one, a field a property, under a
        // profile as without one.
        for dialect in [None, hl] {
            let kinds: Vec<(String, CompletionKind)> =
                completions_for(signature, signature.len(), dialect)
                    .into_iter()
                    .filter(|c| c.label == "valid_on" || c.label == "issuer")
                    .map(|c| (c.label, c.kind))
                    .collect();
            assert_eq!(
                kinds,
                [
                    ("issuer".to_string(), CompletionKind::Property),
                    ("valid_on".to_string(), CompletionKind::Function),
                ],
                "{dialect:?}"
            );
        }
        // A name that only starts like an absent one is kept.
        assert!(!lacks(
            &["pe.signatures[].digest".into()],
            "pe",
            "signatures[].digest_alg"
        ));
        assert!(lacks(
            &["pe.signatures[].digest".into()],
            "pe",
            "signatures[].digest"
        ));
        assert!(lacks(
            &["pe.signatures[].certificates".into()],
            "pe",
            "signatures[].certificates[].issuer"
        ));
    }

    #[test]
    fn completion_contexts() {
        let labels = |text: &str| -> Vec<String> {
            completions(text, text.len())
                .into_iter()
                .map(|i| i.label)
                .collect()
        };
        assert!(labels("import \"").contains(&"pe".to_string()));
        let l = labels("import \"pe\"\nrule a { condition: pe.");
        assert!(
            l.contains(&"number_of_sections".to_string()) && l.contains(&"imphash".to_string())
        );
        // YARA-X's members: none it refuses, and the ones only it has.
        assert!(l.contains(&"MACHINE_ARM64EC".to_string()), "{l:?}");
        assert!(
            !l.contains(&"IMAGE_DEBUG_TYPE_BORLAND".to_string()),
            "{l:?}"
        );
        let l = labels("import \"pe\"\nrule a { condition: pe.sections[0].");
        assert!(l.contains(&"name".to_string()), "{l:?}");
        let l = labels("rule a {\n  strings:\n    $ab = \"x\"\n  condition:\n    #a");
        assert_eq!(l, ["#ab"]);
        let l = labels("rule p { condition: true }\nrule a { condition: ");
        assert!(l.contains(&"p".to_string()) && l.contains(&"filesize".to_string()));
    }

    /// Modules are offered where an import's string is typed, and nowhere else
    /// on its line (#4692).
    #[test]
    fn modules_are_offered_in_the_import_only() {
        for text in [
            "import \"|",
            "import |",
            "import \"p|",
            "import \"p|e\"",
            "import \"|\"\nrule a { condition: true }",
            "import \"pe\" import \"|",
            "  import\t\"|",
            "rule a { condition: true } import \"|",
        ] {
            assert!(
                offered(text, CompletionKind::Module).contains(&"dotnet".into()),
                "{text}"
            );
        }
        for text in [
            "import \"pe\" rule a { condition: pe.| }",
            "import \"pe\" rule a { condition: pe.|",
            "import \"dotnet\" import \"pe\" rule a { condition: pe.| }",
        ] {
            assert!(offered(text, CompletionKind::Module).is_empty(), "{text}");
            let labels: Vec<String> = {
                let (head, tail) = text.split_once('|').unwrap();
                completions(&format!("{head}{tail}"), head.len())
                    .into_iter()
                    .map(|c| c.label)
                    .collect()
            };
            assert!(labels.contains(&"imphash".into()), "{text}: {labels:?}");
        }
        // The imported modules, however the imports share lines; one in a
        // comment is none.
        for (text, modules) in [
            (
                "import \"pe\" import \"math\" rule a { condition: | }",
                vec!["math", "pe"],
            ),
            (
                "import \"pe\" // import \"math\"\nrule a { condition: | }",
                vec!["pe"],
            ),
            ("// import \"pe\"\nrule a { condition: | }", vec![]),
            (
                "import \"pe\" rule a { strings: $s = \"math\" condition: | }",
                vec!["pe"],
            ),
            ("import \"\" rule a { condition: | }", vec![]),
            ("import \"pe\"\n|", vec!["pe"]),
        ] {
            assert_eq!(offered(text, CompletionKind::Module), modules, "{text}");
        }
    }

    /// The hover of an import's module, and not of a word beside one.
    #[test]
    fn the_hover_of_an_import_is_its_strings() {
        // A rule named as the module takes nothing from the import's string.
        let source = "import \"pe\" rule pe { condition: true } rule math { condition: true }";
        let at = |needle: &str| source.find(needle).unwrap();
        assert_eq!(hover(source, at("pe")), Some(module_hover("pe")));
        assert_ne!(hover(source, at("math")), Some(module_hover("math")));
    }

    /// The labels of `kind` completion offers at the `|` of `text`.
    fn offered(text: &str, kind: CompletionKind) -> Vec<String> {
        let (head, tail) = text.split_once('|').unwrap();
        completions(&format!("{head}{tail}"), head.len())
            .into_iter()
            .filter(|c| c.kind == kind)
            .map(|c| c.label)
            .collect()
    }

    /// The rules above the one being edited are offered, never itself nor a
    /// later one, whatever `rule` its name, comments and strings hold (#4343).
    #[test]
    fn completion_offers_only_the_rules_above() {
        // The issue's input, at the offset it gives.
        let issue = "rule my_rule { condition: true }";
        let labels: Vec<String> = completions(issue, issue.len() - 2)
            .into_iter()
            .map(|c| c.label)
            .collect();
        assert!(!labels.contains(&"my_rule".to_string()), "{labels:?}");
        assert!(labels.contains(&"filesize".to_string()), "{labels:?}");
        let cases: &[(&str, &[&str])] = &[
            ("rule my_rule { condition: | }", &[]),
            ("rule my_rule { condition: | true }", &[]),
            (
                "rule a_rule { condition: true } rule b_rule { condition: | true } rule c_rule { condition: true }",
                &["a_rule"],
            ),
            // `rule ` in a comment, a string and a meta value.
            (
                "rule a { condition: true /* a rule here */ and | true }",
                &[],
            ),
            ("rule a { // a rule here\n condition: | true }", &[]),
            (
                "rule a { strings: $s = \"a rule here\" condition: $s and | true }",
                &[],
            ),
            (
                "rule a { meta: d = \"a rule about\" condition: | true }",
                &[],
            ),
            // Another blank, or a comment, after the keyword.
            (
                "rule a { condition: true }\nrule\tb { condition: | true }",
                &["a"],
            ),
            (
                "rule a { condition: true }\nrule\nb { condition: | true }",
                &["a"],
            ),
            (
                "rule a { condition: true }\nrule/**/b { condition: | true }",
                &["a"],
            ),
            ("rule\ta { condition: | true }", &[]),
            // Modifiers and tags.
            (
                "rule a { condition: true } private rule b : a_rule { condition: | true }",
                &["a"],
            ),
            // A rule still being typed.
            (
                "rule a { condition: true }\nrule b_rule { condition: |",
                &["a"],
            ),
            (
                "rule a { condition: true }\nrule b_rule { condition: ( and |\nrule c { condition: true }",
                &["a"],
            ),
            (
                "rule a { condition: true }\nrule b_rule { condition: \"open and |\n}\nrule c { condition: true }",
                &["a"],
            ),
            (
                "rule a { condition: true }\nrule b_rule { strings: $h = { 4D 5A condition: |\nrule c { condition: true }",
                &["a"],
            ),
            // Before, between and after rules: the rule above is the one
            // being edited until the next one's keyword is whole.
            ("| rule a { condition: true }", &[]),
            ("|rule a { condition: true }", &[]),
            (
                "rule a { condition: true } | rule b { condition: true }",
                &[],
            ),
            (
                "rule a { condition: true } rule| b { condition: true }",
                &[],
            ),
            (
                "rule a { condition: true } rule |b { condition: true }",
                &["a"],
            ),
            (
                "rule a { condition: true } rule b { condition: true } |",
                &["a"],
            ),
            ("|", &[]),
        ];
        for (text, rules) in cases {
            assert_eq!(offered(text, CompletionKind::Reference), *rules, "{text}");
        }
    }

    /// The strings offered are those of the rule being edited, wherever its
    /// text holds `rule ` and however the next one starts (#4343).
    #[test]
    fn completion_offers_only_the_rule_s_own_strings() {
        let strings = "strings:\n $x = \"1\"\n $y = \"a rule here\"\n $z = \"2\"\n condition:\n ";
        for text in [
            // A name ending in `rule`, and `rule ` in a string between the
            // definitions and the cursor, or in a comment on either side.
            format!("rule my_rule {{ {strings} $| }}"),
            format!("rule a {{ {strings} /* a rule here */ $| }}"),
            format!("rule a {{\n condition: $|\n/*\nrule x */\n {strings} true }}"),
            // The rules around it, however their keyword is written.
            format!(
                "rule p {{ strings:\n $p = \"p\"\n condition: $p }}\nrule\ta {{ {strings} $| }}"
            ),
            format!(
                "rule p {{ strings:\n $p = \"p\"\n condition: $p }}\nrule\na {{ {strings} $| }}"
            ),
            format!(
                "rule a {{ {strings} $| }}\nrule\tn {{ strings:\n $n = \"n\"\n condition: $n }}"
            ),
            format!("rule a {{ {strings} $| }} rule n {{ strings:\n $n = \"n\"\n condition: $n }}"),
            format!(
                "rule a {{ {strings} $| }}\nprivate rule n {{ strings:\n $n = \"n\"\n condition: $n }}"
            ),
            // Still being typed.
            format!("rule a_rule {{ {strings} $|"),
            format!(
                "rule a_rule {{ {strings} ( and $|\nrule n {{ strings:\n $n = \"n\"\n condition: $n }}"
            ),
        ] {
            assert_eq!(
                offered(&text, CompletionKind::Reference),
                ["$x", "$y", "$z"],
                "{text}"
            );
        }
        // Before any rule there is no string to offer.
        let text = "$|\nrule n { strings:\n $n = \"n\"\n condition: $n }";
        assert_eq!(
            offered(text, CompletionKind::Reference),
            Vec::<String>::new()
        );
    }

    /// The rules completion reads from the tree are the parser's own.
    #[test]
    fn the_tree_s_rules_are_the_parser_s() {
        for source in [
            SIG,
            "",
            "rule a : t u { condition: true } rule b { condition: ( } global private rule c { condition: a }",
            "rule a { condition: true } rule b { condition: a",
            "é rule a { condition: true }",
        ] {
            let shape = |rules: Vec<RuleInfo>| -> Vec<(String, Span, Span, String)> {
                rules
                    .into_iter()
                    .map(|r| (r.name, r.name_span, r.span, r.detail))
                    .collect()
            };
            assert_eq!(
                shape(rules_of(&crate::ast_of_tree(source))),
                shape(rules(source)),
                "{source}"
            );
        }
    }

    #[test]
    fn signature_help_for_calls() {
        let text = "import \"pe\"\nrule a { condition: pe.exports(";
        let h = signature_help(text, text.len()).unwrap();
        assert!(
            h.signatures
                .iter()
                .any(|s| s.label == "exports(string) -> boolean")
        );
        let text = "import \"math\"\nrule a { condition: math.entropy(0, ";
        let h = signature_help(text, text.len()).unwrap();
        assert_eq!(h.active_parameter, 1);
        assert_eq!(
            h.signatures[h.active_signature as usize].parameters.len(),
            2
        );
        let text = "rule a { condition: uint16(";
        assert_eq!(
            signature_help(text, text.len()).unwrap().signatures[0].label,
            "uint16(offset)"
        );
    }

    #[test]
    fn signature_help_reads_no_string_regexp_or_comment() {
        // #4635: the scan backwards from the cursor counted their text.
        for text in [
            "\"a, b\"",
            "\"a)\"",
            "\"(a\"",
            "/a,(b)/",
            "/a\\),/",
            "1 /* a, (b */",
            "1 // a, b)\n",
        ] {
            let text = format!("import \"math\"\nrule a {{ condition: math.entropy({text}, ");
            let h = signature_help(&text, text.len()).unwrap_or_else(|| panic!("{text}"));
            assert_eq!(h.active_parameter, 1, "{text}");
            assert!(h.signatures[0].label.starts_with("entropy("), "{text}");
        }
        // A closed call holds the cursor no longer.
        let text = "rule a { condition: uint16(0) == 0x5A4D and ";
        assert_eq!(signature_help(text, text.len()), None);
        // A call left open in a rule above is not the one the cursor is in,
        // and a name that holds `condition` ends nothing.
        let text = "rule a { condition: uint16(\n}\nrule b { condition: true ";
        assert_eq!(signature_help(text, text.len()), None);
        let text =
            "import \"math\"\nrule a { condition: math.entropy(\n filesize /* condition */, ";
        assert_eq!(
            signature_help(text, text.len()).unwrap().active_parameter,
            1
        );
    }

    #[test]
    fn folding_rules_and_sections() {
        let spans = folding(SIG);
        assert!(spans.iter().any(|s| SIG.get(s.0..s.0 + 4) == Some("rule")));
        assert!(
            spans
                .iter()
                .any(|s| SIG.get(s.0..).unwrap().starts_with("strings:"))
        );
    }

    #[test]
    fn an_offset_inside_a_character_is_answered_empty() {
        // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
        // query) can reach the engine as the second byte of `\u{e9}`.
        let src = "rule r { strings: $a = \"\u{e9}\" condition: $a }";
        let inside = src.find('\u{e9}').unwrap() + 1;
        assert!(completions(src, inside).is_empty());
        assert_eq!(hover(src, inside), None);
        assert!(signature_help(src, inside).is_none());
    }

    /// The text the helpers cut around multi-byte text is read whole.
    #[test]
    fn helpers_read_multi_byte_text() {
        assert_eq!(unsigiled("$é"), "é");
        assert_eq!(unsigiled("#😀"), "😀");
        assert_eq!(unsigiled("@a"), "a");
        assert_eq!(unsigiled("!a"), "a");
        assert_eq!(crate::catalog::parent_of("é.😀.x"), "é.😀");
        assert_eq!(crate::catalog::parent_of("é😀"), "");
        let source = "é\nrule é😀 {\n  strings:\n    $é = \"😀\"\n    $b😀 = \"x\"\n    $c = \"é\"\n  condition:\n    $\n}\nrule z { strings: $z = \"z\" condition: $z }";
        let cursor = source.find("$\n").unwrap() + 1;
        // `$é` and `$b😀` are not YARA names: only `$c` is defined.
        assert_eq!(strings_in_rule(source, cursor), ["c"]);
        assert_eq!(
            line_at(source, source.find("rule").unwrap()),
            Some("rule é😀 {")
        );
        assert_eq!(line_at(source, 0), Some("é"));
        assert_eq!(word_at("é abc😀", "é a".len()), ("é ".len(), "abc"));
        let chain = "é pe.sections[é].name";
        assert_eq!(
            chain_before(chain, chain.len()),
            ("é ".len(), "pe.sections[é].name")
        );
        let labels: Vec<String> = completions(source, cursor)
            .into_iter()
            .map(|c| c.label)
            .collect();
        assert_eq!(labels, ["$c"]);
        let call = "rule é { condition: uint16(\né😀";
        assert!(signature_help(call, call.len()).is_some());
        let after = "rule é {\n condition: é😀 }\n é";
        assert!(signature_help(after, after.len()).is_none());
    }
}
