//! YARA rules under the HarfangLab and Bitdefender profiles, and with none (#2773):
//! a signature file drawn from the grammar of `yara-x-parser` (the language the
//! engine checks) and the module catalogue the engine compiles in.
//!
//! A file is imports, then one to three rules: modifiers, tags, a `meta:` section,
//! a `strings:` section (text strings with their modifiers, hex strings with
//! wildcards, jumps and alternatives, regular expressions) and a `condition:`
//! drawn over those strings and over the members and functions of the imported
//! modules, with their types from the catalogue. Every string is used, the
//! rules are named once, and a rule refers only to rules above it, so a draw
//! is clean unless it has a [`Flaw`]. About one file in ten has one: an empty
//! text string, an empty `of` tuple, a call with no arguments, a module or a name
//! nothing defines, an `include`. Under the Bitdefender profile, which takes
//! ASCII only, one file in thirty has a character outside it.
//!
//! The profile decides what is written: YARA-X-only syntax (`with`, booleans in an
//! `of` tuple, digit separators, regexp flags, `.len()`) only in a raw `.yar`
//! file, which allows it.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use arbitrary::Unstructured;
use opentide_yara::Dialect;
use opentide_yara::catalog::{Catalog, Kind, Member};

use super::combine::{Depth, Flaw, Flaws, length, weighted};
use crate::generate::Draw;
use crate::{choose, dispatch};

/// How many files in a hundred have a flaw.
const FLAW_PERCENT: u8 = 10;

/// What the generator reads of one module of the catalogue: the members with a
/// type it can write an expression of, and the functions with their overloads.
#[derive(Debug, Default)]
pub(super) struct Module {
    /// Integer members (constants and fields), as written.
    pub(super) integers: Vec<String>,
    /// Float members.
    pub(super) floats: Vec<String>,
    /// String members.
    pub(super) strings: Vec<String>,
    /// Boolean members (plain fields, not calls).
    pub(super) booleans: Vec<String>,
    /// Functions: the path and, per overload, its argument letters and result.
    pub(super) functions: Vec<(String, Vec<(String, String)>)>,
    /// Arrays of structures (`pe.sections`) and the scalar fields of an element.
    pub(super) arrays: Vec<(String, Vec<(String, Kind)>)>,
    /// Dictionaries of strings (`pe.version_info["k"]`).
    pub(super) dicts: Vec<String>,
}

#[cfg(test)]
pub(super) fn modules_for_tests() -> &'static BTreeMap<String, Module> {
    modules(None)
}

/// The modules a file may import under the profile `dialect` names (`None`: a
/// raw file), from the engine's catalogue: without the members the profile's
/// agents lack (`absent_members`, #4213), which that profile refuses.
fn modules(dialect: Option<Dialect>) -> &'static BTreeMap<String, Module> {
    static RAW: OnceLock<BTreeMap<String, Module>> = OnceLock::new();
    static HARFANGLAB: OnceLock<BTreeMap<String, Module>> = OnceLock::new();
    static BITDEFENDER: OnceLock<BTreeMap<String, Module>> = OnceLock::new();
    let slot = match dialect {
        None => &RAW,
        Some(Dialect::Harfanglab) => &HARFANGLAB,
        Some(Dialect::Bitdefender) => &BITDEFENDER,
    };
    slot.get_or_init(|| {
        let catalog = Catalog::cached();
        let absent: &[String] = dialect
            .and_then(|d| catalog.profiles.get(d.key()))
            .map_or(&[], |profile| profile.absent_members.as_slice());
        let mut out = BTreeMap::new();
        for name in &catalog.known_modules {
            let mut module = Module::default();
            let children = |path: &str| {
                catalog
                    .children(name, path)
                    .filter(|m| !absent.iter().any(|a| *a == format!("{name}.{}", m.path)))
                    .cloned()
                    .collect()
            };
            collect(&children, &catalog.keywords, "", &mut module);
            out.insert(name.clone(), module);
        }
        out
    })
}

/// Whether the member at `path` is written by its path: not an element's (`[]`)
/// or a key's (`{}`), and no segment named like a keyword
/// (`macho.segments[].filesize`).
fn writable(path: &str, keywords: &std::collections::BTreeSet<String>) -> bool {
    !path.contains("[]")
        && !path.contains("{}")
        && !path
            .split('.')
            .any(|segment| keywords.contains(segment.trim_end_matches("[]")))
}

/// The members of a module directly under a path (`""`: the module itself), as
/// `Catalog::children` lists them.
type Children<'a> = dyn Fn(&str) -> Vec<Member> + 'a;

/// Reads the members under `path` of a module (`children` lists them), a level
/// at a time: a structure is walked into, an array keeps its element's scalar
/// fields (an array of scalars has none: no member is under its `[]`), a
/// dictionary of strings is kept.
fn collect(
    children: &Children<'_>,
    keywords: &std::collections::BTreeSet<String>,
    path: &str,
    into: &mut Module,
) {
    for member in children(path) {
        if !writable(&member.path, keywords) {
            continue;
        }
        let name = member.path.clone();
        match member.kind {
            Kind::Integer => into.integers.push(name),
            Kind::Float => into.floats.push(name),
            Kind::String => into.strings.push(name),
            Kind::Boolean => into.booleans.push(name),
            Kind::Struct => collect(children, keywords, &member.path, into),
            Kind::Function => {
                let overloads: Vec<(String, String)> = member
                    .overloads
                    .iter()
                    .filter(|o| !o.args.contains('?') && !o.args.contains('b'))
                    .map(|o| (o.args.clone(), o.ret.clone()))
                    .collect();
                if !overloads.is_empty() {
                    into.functions.push((name, overloads));
                }
            }
            Kind::Array => {
                let element = format!("{}[]", member.path);
                let fields: Vec<(String, Kind)> = children(&element)
                    .into_iter()
                    .filter_map(|m| {
                        let leaf = m.path.strip_prefix(element.as_str())?.strip_prefix('.')?;
                        (matches!(m.kind, Kind::Integer | Kind::String)
                            && !leaf.contains(['[', '{'])
                            && !keywords.contains(leaf))
                        .then(|| (leaf.to_owned(), m.kind))
                    })
                    .collect();
                if !fields.is_empty() {
                    into.arrays.push((name, fields));
                }
            }
            Kind::Dict if member.element == Some(Kind::String) => into.dicts.push(name),
            _ => {}
        }
    }
}

/// A rule file drawn from `u`, for the profile `dialect` names (`None`: a raw
/// `.yar` file).
pub fn rule(u: &mut Unstructured<'_>, dialect: Option<Dialect>) -> String {
    drawn(u, dialect).text
}

/// A rule file and what the generator knows is wrong with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Drawn {
    /// The file.
    pub text: String,
    /// Its [`Flaw`], when the flaw drawn found a place.
    pub flaw: Option<Flaw>,
    /// A Bitdefender file that may have a character outside ASCII, the one
    /// error that profile adds.
    pub non_ascii: bool,
    /// A file under a profile that refuses YARA-X-only syntax whose every rule
    /// ends its condition with a `with`: a `yara_x_only_syntax` error.
    pub yara_x: bool,
}

/// [`rule`], with its [`Drawn::flaw`]: a file with no flaw has no error but,
/// under [`Drawn::non_ascii`], Bitdefender's ASCII check, and under
/// [`Drawn::yara_x`], the profile's refusal of YARA-X-only syntax (the `yara`
/// target holds every draw to it). One file in thirty of a profile slips.
pub fn drawn(u: &mut Unstructured<'_>, dialect: Option<Dialect>) -> Drawn {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    let drawn_flaw = flaws.flaw();
    let non_ascii = dialect == Some(Dialect::Bitdefender) && draw.chance(1, 30);
    let yara_x = dialect.is_some() && draw.chance(1, 30);
    let mut file = File {
        d: draw,
        flaws,
        dialect,
        ascii_only: dialect == Some(Dialect::Bitdefender) && !non_ascii,
        imports: Vec::new(),
        rules: Vec::new(),
        strings: Vec::new(),
        used: Vec::new(),
        loops: Vec::new(),
        depth: Depth::new(3),
        booleans: false,
        yara_x_slip: yara_x,
    };
    let text = file.file();
    Drawn {
        text,
        flaw: drawn_flaw.filter(|_| !file.flaws.pending()),
        non_ascii,
        yara_x,
    }
}

/// A rule file drawn from `u` for the platform a setting names (`harfanglab`,
/// `bitdefender`, or none).
pub fn rule_for(u: &mut Unstructured<'_>, platform: &str) -> String {
    rule(u, Dialect::for_platform(platform))
}

/// [`drawn`] for the platform a setting names.
pub fn drawn_for(u: &mut Unstructured<'_>, platform: &str) -> Drawn {
    drawn(u, Dialect::for_platform(platform))
}

/// A string of the rule being written.
#[derive(Debug, Clone)]
struct Str {
    /// The identifier without its `$`; empty for an anonymous string.
    name: String,
    /// A text or regexp string reads as text, a hex string as bytes.
    hex: bool,
}

struct File<'u, 'a> {
    d: Draw<'u, 'a>,
    flaws: Flaws,
    dialect: Option<Dialect>,
    ascii_only: bool,
    imports: Vec<String>,
    rules: Vec<String>,
    strings: Vec<Str>,
    used: Vec<bool>,
    /// The integer variables the loops around the term being written bind.
    loops: Vec<String>,
    depth: Depth,
    /// Whether the last set of an `of` is a tuple of booleans (YARA-X only), which takes no `at` or `in`.
    booleans: bool,
    /// Whether each rule's condition ends with a `with` (YARA-X only) under a
    /// profile that refuses it ([`Drawn::yara_x`]).
    yara_x_slip: bool,
}

/// Text values, as the body of a double-quoted string: escapes, inner quotes,
/// paths, text that looks like syntax.
const TEXT: &[&str] = &[
    "cmd.exe",
    "powershell -enc ",
    "C:\\\\Windows\\\\System32\\\\cmd.exe",
    "say \\\"hi\\\"",
    "tab\\there",
    "line\\nbreak\\r",
    "\\x41\\x42\\x43",
    "http://host.test/a?b=1&c=2",
    "a b c",
    "'single'",
    "$notastring",
    "{ 4D 5A }",
    "/not regex/",
    "a//b",
    "a/*b*/c",
    "100%s",
    "MZ",
    "This program cannot be run in DOS mode",
    "\\\\\\\\server\\\\share",
    "x\\\\",
];

/// Text outside ASCII: two, three and four bytes in UTF-8, and a right-to-left mark.
const WIDE_TEXT: &[&str] = &[
    "caf\u{e9}",
    "\u{65e5}\u{672c}\u{8a9e}",
    "\u{1F600}",
    "na\u{ef}ve \u{202e}",
];

/// Words rule names are built from (none is a keyword or a module).
const NAMES: &[&str] = &[
    "suspicious",
    "dropper",
    "loader",
    "packed",
    "beacon",
    "stealer",
    "wiper",
    "backdoor",
    "Ransom",
    "x",
    "_hidden",
    "R2D2",
];

/// Tags.
const TAGS: &[&str] = &["malware", "apt", "pe", "generic", "t1059", "Tag_2"];

/// Meta keys (none is a keyword).
const META_KEYS: &[&str] = &[
    "author",
    "description",
    "reference",
    "date",
    "hash",
    "score",
    "version",
    "severity",
];

/// Regexp atoms with a lazy quantifier, which only go with each other.
const LAZY_ATOMS: &[&str] = &["a.*?b", "\\w+?x", "[0-9]{2,}?", "y*?z+?"];

/// The heads of YARA-X's groups (`(?flags:...)`, `(?P<name>...)`): flags set,
/// cleared, both, and the two ways to name a group.
const FLAG_GROUPS: &[&str] = &["i", "s", "is", "i-s", "-s", "P<g1>", "<g_2>"];

/// The `with` a file drawn to slip writes under a profile that refuses
/// YARA-X-only syntax: its one error, `yara_x_only_syntax`.
fn slip_with(depth: usize) -> String {
    format!("with slip{depth} = 1 : ( slip{depth} == 1 )")
}

/// `rest` in a group with the head `head`: `(?i-s:rest)`, `(?P<g1>rest)`.
fn flag_group(head: &str, rest: &str) -> String {
    if head.ends_with('>') {
        format!("(?{head}{rest})")
    } else {
        format!("(?{head}:{rest})")
    }
}

/// A regexp's building blocks, each a complete atom of a regexp.
const REGEX_ATOMS: &[&str] = &[
    "abc",
    "\\x41\\x42",
    "[a-z]+",
    "[^\\n]*",
    "\\w+@\\w+",
    "(ab|cd)+",
    "(foo|bar|baz)",
    "\\d{2,4}",
    "[0-9a-fA-F]{8}",
    "\\.exe",
    "\\/",
    "[\\]x]",
    "a.c",
    "\\bword\\b",
    "x{3,}",
    "(a|b)?c",
    "\\\\",
    "\\t",
    "\\s+",
    "\\\"",
    "\\$a",
    "\\(\\)",
];

/// How many bytes the text of a string literal has once its escapes are read
/// (`\\x41` is one, `\\"` is one).
fn unescaped_len(body: &str) -> usize {
    let mut length = 0;
    let mut chars = body.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if chars.next() == Some('x') {
                chars.next();
                chars.next();
            }
            length += 1;
        } else {
            length += c.len_utf8();
        }
    }
    length
}

impl File<'_, '_> {
    /// The modules this file's profile takes ([`modules`]).
    fn modules(&self) -> &'static BTreeMap<String, Module> {
        modules(self.dialect)
    }

    /// Writes a name no other rule of the file has.
    fn rule_name(&mut self) -> String {
        let word = *self.d.pick_ref(NAMES);
        let name = format!("{word}_{}", self.rules.len());
        self.rules.push(name.clone());
        name
    }

    fn comment(&mut self) -> String {
        choose!(self.d;
            1 => format!("// {}\n", self.d.word()),
            1 => format!("/* {} */ ", self.d.word()),
            else 4 => String::new(),
        )
    }

    fn file(&mut self) -> String {
        let mut out = String::new();
        let names: Vec<&String> = self.modules().keys().collect();
        let count = *weighted(&mut self.d, &[(5, 0usize), (6, 1), (3, 2), (1, 4)]);
        for _ in 0..count {
            let mut name = (*self.d.pick_ref(&names)).clone();
            if self.flaws.take(Flaw::UnknownName) {
                name = format!("no_{}_module", self.d.word());
            }
            if !self.imports.contains(&name) {
                out.push_str(&format!("{}import \"{name}\"\n", self.comment()));
                self.imports.push(name);
            }
        }
        if self.flaws.take(Flaw::MissingArgument) {
            out.push_str("include \"other.yar\"\n");
        }
        let rules = *weighted(&mut self.d, &[(6, 1usize), (3, 2), (1, 3)]);
        for at in 0..rules {
            let last = at + 1 == rules;
            out.push_str(&self.rule_decl(last));
        }
        out
    }

    fn rule_decl(&mut self, last: bool) -> String {
        let mut out = self.comment();
        // The last rule has no modifier, so that a file is never only private
        // or global rules (`yara_empty_signature`).
        if !last {
            out.push_str(choose!(self.d;
                1 => "private ",
                1 => "global ",
                else 4 => "",
            ));
        }
        let name = self.rule_name();
        out.push_str(&format!("rule {name}"));
        let tags = *weighted(&mut self.d, &[(6, 0usize), (2, 1), (1, 3)]);
        if tags > 0 {
            let mut chosen: Vec<&str> = Vec::new();
            for _ in 0..tags {
                let tag = *self.d.pick_ref(TAGS);
                if !chosen.contains(&tag) {
                    chosen.push(tag);
                }
            }
            out.push_str(&format!(" : {}", chosen.join(" ")));
        }
        out.push_str(" {\n");
        if self.d.chance(2, 3) {
            out.push_str(&self.meta());
        }
        self.strings.clear();
        let strings = if self.d.chance(3, 4) {
            self.strings_section()
        } else {
            String::new()
        };
        out.push_str(&strings);
        self.used = vec![false; self.strings.len()];
        self.loops.clear();
        let mut condition = self.condition();
        if self.yara_x_slip {
            condition = format!("({condition}) and {}", slip_with(self.loops.len()));
        }
        out.push_str(&format!("  condition:\n    {condition}\n}}\n"));
        out
    }

    fn meta(&mut self) -> String {
        let mut out = String::from("  meta:\n");
        let count = 1 + self.d.below(4);
        let mut keys: Vec<&str> = Vec::new();
        for _ in 0..count {
            let key = *self.d.pick_ref(META_KEYS);
            if keys.contains(&key) {
                continue;
            }
            keys.push(key);
            let value = choose!(self.d;
                1 => self.d.below(1000).to_string(),
                1 => (*self.d.pick_ref(&["true", "false"])).to_owned(),
                1 => "\"\"".to_owned(),
                1 if self.dialect.is_none() && self.d.flip() => format!("{}.{}", self.d.below(10), self.d.below(100)),
                else 2 => format!("\"{}\"", self.text_value()),
            );
            out.push_str(&format!("    {key} = {value}\n"));
        }
        if self.dialect == Some(Dialect::Harfanglab) && !keys.contains(&"context") {
            let context = *self
                .d
                .pick_ref(&["file", "memory", "file.pe", "file,memory"]);
            out.push_str(&format!("    context = \"{context}\"\n"));
        }
        out
    }

    /// The body of a text value: ASCII, or (outside the Bitdefender profile, bar
    /// one file in thirty) a character that is not.
    fn text_value(&mut self) -> String {
        if !self.ascii_only && self.d.chance(1, 6) {
            return (*self.d.pick_ref(WIDE_TEXT)).to_owned();
        }
        (*self.d.pick_ref(TEXT)).to_owned()
    }

    fn strings_section(&mut self) -> String {
        let mut out = String::from("  strings:\n");
        // A rule of more than eight strings, which the engine looks up by an index.
        let count = choose!(self.d;
            12 => length(&mut self.d, 1, 5),
            else 1 => length(&mut self.d, 9, 12),
        );
        for at in 0..count {
            let anonymous = self.d.chance(1, 12);
            let hidden = self.d.chance(1, 10);
            let name = if anonymous {
                String::new()
            } else if hidden {
                format!("_h{at}")
            } else {
                format!("s{at}")
            };
            let (body, hex) = choose!(self.d;
                5 => (self.text_string(), false),
                3 => (self.hex_string(), true),
                else 3 => (self.regex_string(), false),
            );
            out.push_str(&format!("    ${name} = {body}\n"));
            self.strings.push(Str { name, hex });
        }
        out
    }

    fn text_string(&mut self) -> String {
        let value = if self.flaws.take(Flaw::EmptyList) {
            String::new()
        } else {
            // A string of 3 bytes or more, so that `base64` takes it.
            let mut value = self.text_value();
            while unescaped_len(&value) < 3 {
                value.push('x');
            }
            value
        };
        let mods = self.text_modifiers(unescaped_len(&value) >= 3);
        format!("\"{value}\"{mods}")
    }

    /// The modifiers of a text string, a set the compiler takes.
    fn text_modifiers(&mut self, base64_ok: bool) -> String {
        // `base64` only where the string has the three bytes it needs: a false
        // guard writes no modifier, as the first alternative does.
        choose!(self.d;
            5 => String::new(),
            3 => self.plain_modifiers(),
            2 => self.xor_modifiers(),
            4 if base64_ok => self.base64_modifiers(),
            else 0 => String::new(),
        )
    }

    /// `nocase`, `wide`, `ascii`, `fullword`, `private`: each once, or not at all.
    fn plain_modifiers(&mut self) -> String {
        let mut out = String::new();
        for word in ["nocase", "wide", "ascii", "fullword", "private"] {
            if self.d.chance(1, 3) {
                out.push_str(&format!(" {word}"));
            }
        }
        out
    }

    /// `xor`, with a key or a range of keys, and some of `wide`, `ascii`,
    /// `fullword`, `private`.
    fn xor_modifiers(&mut self) -> String {
        let mut out = choose!(self.d;
            1 => " xor".to_owned(),
            1 => format!(" xor({})", self.d.below(256)),
            1 => self.xor_range(),
            else 1 => format!(" xor(0x{:02X}-0xFF)", self.d.below(200)),
        );
        for word in ["wide", "ascii", "fullword", "private"] {
            if self.d.chance(1, 4) {
                out.push_str(&format!(" {word}"));
            }
        }
        out
    }

    /// ` xor(low-high)`, the high end not below the low.
    fn xor_range(&mut self) -> String {
        let low = self.d.below(100);
        format!(" xor({low}-{})", low + self.d.below(100))
    }

    /// `base64` or `base64wide`, now and then with an alphabet, and some of
    /// `private`, `ascii`.
    fn base64_modifiers(&mut self) -> String {
        let mut out = String::new();
        let word = if self.d.flip() {
            "base64"
        } else {
            "base64wide"
        };
        if self.d.chance(1, 3) {
            out.push_str(&format!(" {word}(\"{}\")", self.alphabet()));
        } else {
            out.push_str(&format!(" {word}"));
        }
        if self.d.chance(1, 4) {
            out.push_str(" private");
        }
        if self.d.chance(1, 5) {
            out.push_str(" ascii");
        }
        out
    }

    /// A base64 alphabet: the standard one, rotated.
    fn alphabet(&mut self) -> String {
        let standard: Vec<char> =
            "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
                .chars()
                .collect();
        let by = self.d.below(64);
        (0..64).map(|i| standard[(i + by) % 64]).collect()
    }

    fn hex_byte(&mut self) -> String {
        choose!(self.d;
            10 => format!("{:02X}", self.d.below(256)),
            2 => "??".to_owned(),
            1 => format!("{:X}?", self.d.below(16)),
            1 => format!("?{:x}", self.d.below(16)),
            else 2 => format!("{:02x}", self.d.below(256)),
        )
    }

    /// A jump, as written between two bytes.
    fn hex_jump(&mut self) -> String {
        choose!(self.d;
            1 => format!("[{}]", 1 + self.d.below(8)),
            1 => self.hex_jump_range(),
            1 => "[-]".to_owned(),
            1 => format!("[{}-]", self.d.below(8)),
            1 => format!("[-{}]", 1 + self.d.below(8)),
            else 1 => format!("[{}-{}]", self.d.below(3), 3 + self.d.below(300)),
        )
    }

    /// `[low-high]`, the high end not below the low.
    fn hex_jump_range(&mut self) -> String {
        let low = 1 + self.d.below(8);
        format!("[{low}-{}]", low + self.d.below(8))
    }

    /// A hex string: bytes, wildcards, nibbles, `~` bytes, jumps and alternatives,
    /// never starting or ending with a jump.
    fn hex_string(&mut self) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return "{ }".to_owned();
        }
        let mut parts: Vec<String> = Vec::new();
        let count = length(&mut self.d, 1, 9);
        for at in 0..count {
            if at > 0 && self.d.chance(1, 5) {
                parts.push(self.hex_jump());
            }
            let part = choose!(self.d;
                1 => self.hex_alternative(),
                1 => format!("~{:02X}", self.d.below(256)),
                1 => format!("~{:X}?", self.d.below(16)),
                else 5 => self.hex_byte(),
            );
            parts.push(part);
            // A jump needs a byte on both sides, and two jumps do not follow
            // each other: the loop writes one after a part and a part after it.
        }
        let body = parts.join(" ");
        let body = choose!(self.d;
            1 => format!("{} // {}\n    ", body, self.d.word()),
            1 => format!("{} /* {} */", body, self.d.word()),
            else 6 => body,
        );
        let private = if self.d.chance(1, 8) { " private" } else { "" };
        format!("{{ {body} }}{private}")
    }

    /// `( a | b )` or `( a | b | c )`: two or three branches.
    fn hex_alternative(&mut self) -> String {
        let branches = 2 + self.d.below(2);
        let branches: Vec<String> = (0..branches).map(|_| self.hex_branch()).collect();
        format!("( {} )", branches.join(" | "))
    }

    /// One branch of a hex alternative: a byte, then a jump or a byte, then a byte.
    fn hex_branch(&mut self) -> String {
        let mut out = vec![self.hex_byte()];
        let rest: Vec<String> = choose!(self.d;
            1 => vec![format!("[{}]", 1 + self.d.below(4)), self.hex_byte()],
            1 => vec![self.hex_byte(), self.hex_byte()],
            1 => vec![self.hex_jump(), self.hex_byte()],
            else 2 => Vec::new(),
        );
        out.extend(rest);
        out.join(" ")
    }

    /// A regexp string. It starts with a literal run, so that it cannot match the
    /// empty string, which the compiler refuses.
    fn regex_string(&mut self) -> String {
        let word = self.d.word().to_owned();
        let mut rest = String::new();
        if self.d.chance(1, 8) {
            // Lazy quantifiers only: the compiler refuses a mix of greedy and lazy.
            rest.push_str(self.d.pick_ref(LAZY_ATOMS));
        } else {
            let atoms = length(&mut self.d, 0, 3);
            for _ in 0..atoms {
                rest.push_str(self.d.pick_ref(REGEX_ATOMS));
            }
        }
        // YARA-X's flag and named groups (`(?i:...)`, `(?P<g1>...)`), in a raw file only.
        if self.dialect.is_none() && self.d.chance(1, 6) {
            rest = flag_group(self.d.pick_ref(FLAG_GROUPS), &rest);
        }
        let mut body = format!("{word}{rest}");
        if self.d.chance(1, 8) {
            body.insert(0, '^');
        }
        if self.d.chance(1, 8) {
            body.push('$');
        }
        let mut flags = String::new();
        if self.d.chance(1, 4) {
            flags.push('i');
        }
        if self.d.chance(1, 6) {
            flags.push('s');
        }
        let mods = self.text_modifiers(false);
        // `xor` and `base64` take no regexp; `fullword`, `wide`, `ascii`, `nocase`
        // and `private` do.
        let mods = if mods.contains("xor") || mods.contains("base64") {
            String::new()
        } else {
            mods
        };
        format!("/{body}/{flags}{mods}")
    }

    // ------------------------------------------------------------ the condition

    fn condition(&mut self) -> String {
        let mut out = self.boolean();
        let mut unused: Vec<String> = Vec::new();
        let mut anonymous = false;
        for (at, string) in self.strings.iter().enumerate() {
            if self.used[at] || string.name.starts_with('_') {
                continue;
            }
            if string.name.is_empty() {
                anonymous = true;
            } else {
                unused.push(format!("${}", string.name));
            }
        }
        if anonymous {
            out = format!("({out}) {} any of them", self.connective());
        } else if !unused.is_empty() {
            let tuple = if unused.len() == 1 {
                unused.remove(0)
            } else {
                format!("any of ({})", unused.join(", "))
            };
            out = format!("({out}) {} {tuple}", self.connective());
        }
        out
    }

    fn connective(&mut self) -> &'static str {
        if self.d.chance(2, 3) { "and" } else { "or" }
    }

    /// A boolean expression.
    fn boolean(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(5, 1usize), (4, 2), (2, 3)]);
        let mut out = self.term();
        for _ in 1..count {
            let joiner = if self.d.chance(2, 3) { "and" } else { "or" };
            let next = self.term();
            let mut break_line = String::new();
            if self.d.chance(1, 6) {
                break_line.push('\n');
                break_line.push_str("    ");
            }
            out = format!("{out} {joiner} {break_line}{next}");
        }
        out
    }

    /// A parenthesised boolean, one level down, or a plain term at the bound.
    fn nested(&mut self) -> String {
        if !self.depth.enter() {
            return "true".to_owned();
        }
        let inner = self.boolean();
        self.depth.leave();
        format!("({inner})")
    }

    fn string_with(&mut self, want_hex: Option<bool>) -> Option<usize> {
        let candidates: Vec<usize> = self
            .strings
            .iter()
            .enumerate()
            .filter(|(_, s)| !s.name.is_empty() && want_hex.is_none_or(|h| h.eq(&s.hex)))
            .map(|(at, _)| at)
            .collect();
        if candidates.is_empty() {
            return None;
        }
        let at = *self.d.pick_ref(&candidates);
        self.used[at] = true;
        Some(at)
    }

    fn term(&mut self) -> String {
        choose!(self.d;
            6 => self.string_term(),
            3 => self.count_term(),
            4 => self.of_term(),
            5 => self.module_term(),
            3 => self.file_term(),
            4 => self.for_term(),
            4 => self.string_operator_term(),
            3 => self.nested(),
            2 => self.negated_term(),
            3 => self.rule_ref(),
            2 => self.with_term(),
            1 => (*self.d.pick_ref(&["true", "false"])).to_owned(),
            else 1 => self.defined_term(),
        )
    }

    /// `not <term>`.
    fn negated_term(&mut self) -> String {
        let inner = self.term();
        format!("not {inner}")
    }

    fn rule_ref(&mut self) -> String {
        // The rules above this one that are not the one being written.
        let above = self.rules.len().saturating_sub(1);
        if above > 0 && self.d.chance(2, 3) {
            return self.rules[self.d.below(above)].clone();
        }
        self.file_term()
    }

    /// `$s`, `$s at N`, `$s in (a..b)`.
    fn string_term(&mut self) -> String {
        let Some(at) = self.string_with(None) else {
            return self.file_term();
        };
        let name = self.strings[at].name.clone();
        if self.flaws.take(Flaw::UnknownName) {
            return format!("$undefined_{}", self.d.below(100));
        }
        choose!(self.d;
            1 => format!("${name} at {}", self.offset()),
            1 => self.string_in_range(&name),
            1 => format!("${name} in (filesize - {}..filesize)", self.d.below(4096)),
            else 2 => format!("${name}"),
        )
    }

    /// `$s in (low..high)`, the high end not below the low.
    fn string_in_range(&mut self, name: &str) -> String {
        let low = self.d.below(1000);
        format!("${name} in ({low}..{})", low + self.d.below(5000))
    }

    /// `#s > N`, `@s[1] < N`, `!s == N`.
    fn count_term(&mut self) -> String {
        let Some(at) = self.string_with(None) else {
            return self.file_term();
        };
        let name = self.strings[at].name.clone();
        let compare = *self.d.pick_ref(&["==", "!=", "<", "<=", ">", ">="]);
        let left = choose!(self.d;
            1 => format!("#{name}"),
            1 => format!("@{name}"),
            1 => format!("@{name}[{}]", 1 + self.d.below(3)),
            1 => format!("!{name}"),
            else 1 => format!("!{name}[{}]", 1 + self.d.below(3)),
        );
        format!("{left} {compare} {}", self.small_int())
    }

    /// `any of them`, `2 of ($a, $b)`, `all of ($s*)`, `50% of them`, with a range
    /// or an offset.
    fn of_term(&mut self) -> String {
        if self.strings.is_empty() {
            return self.module_term();
        }
        let quantifier = choose!(self.d;
            1 => "any".to_owned(),
            1 => "all".to_owned(),
            1 => "none".to_owned(),
            1 => format!("{}", 1 + self.d.below(3)),
            1 => format!("{}%", 1 + self.d.below(100)),
            1 => "1".to_owned(),
            else 1 => "any".to_owned(),
        );
        self.booleans = false;
        let set = self.string_set();
        // The draw is made whatever the set is; `at` and `in` take neither a
        // tuple of booleans nor a percentage.
        let tail = choose!(self.d;
            1 if self.tail_allowed(&quantifier) => format!(" at {}", self.d.below(5000)),
            1 if self.tail_allowed(&quantifier) => self.of_in_range(),
            else 6 => String::new(),
        );
        if self.flaws.take(Flaw::EmptyList) {
            return format!("{quantifier} of (){tail}");
        }
        // `at` and `in` take a quantifier of one string at a time: keep the
        // tuple to what the compiler reads without a warning.
        format!("{quantifier} of {set}{tail}")
    }

    /// Whether an `of` over the set just written takes ` at N` or ` in (a..b)`:
    /// not a tuple of booleans, and not a percentage of strings.
    fn tail_allowed(&self, quantifier: &str) -> bool {
        !self.booleans && !quantifier.ends_with('%')
    }

    /// ` in (low..high)`, the high end not below the low.
    fn of_in_range(&mut self) -> String {
        let low = self.d.below(1000);
        format!(" in ({low}..{})", low + self.d.below(5000))
    }

    /// `them`, a tuple of strings, a tuple with a wildcard, and (outside a profile) a tuple of booleans.
    fn string_set(&mut self) -> String {
        let named: Vec<usize> = (0..self.strings.len())
            .filter(|at| !self.strings[*at].name.is_empty())
            .collect();
        if named.is_empty() || self.d.chance(1, 3) {
            self.used.fill(true);
            return "them".to_owned();
        }
        if self.d.chance(1, 5) {
            // `$s*` matches the strings whose names start with `s`.
            let mut any = false;
            for at in &named {
                if self.strings[*at].name.starts_with('s') {
                    self.used[*at] = true;
                    any = true;
                }
            }
            if any {
                return "($s*)".to_owned();
            }
        }
        if self.dialect.is_none() && self.d.chance(1, 8) {
            // A tuple of booleans: YARA-X only.
            let a = self.file_term();
            let b = self.file_term();
            self.booleans = true;
            return format!("({a}, {b})");
        }
        let count = 1 + self.d.below(named.len().min(3));
        let mut chosen = Vec::new();
        for _ in 0..count {
            let at = *self.d.pick_ref(&named);
            self.used[at] = true;
            let name = format!("${}", self.strings[at].name);
            if !chosen.contains(&name) {
                chosen.push(name);
            }
        }
        format!("({})", chosen.join(", "))
    }

    /// A loop: over a range, a tuple of integers, a module's array, or strings.
    fn for_term(&mut self) -> String {
        let quantifier = *self.d.pick_ref(&["any", "all", "none", "2", "1"]);
        if self.depth.left() == 0 {
            return self.file_term();
        }
        self.depth.enter();
        let text = choose!(self.d;
            1 if !self.strings.is_empty() => Some(self.for_of_strings(quantifier)),
            1 => Some(self.for_in_range(quantifier)),
            else 2 => self.array_loop(quantifier),
        );
        let Some(text) = text else {
            self.depth.leave();
            return self.file_term();
        };
        self.depth.leave();
        text
    }

    /// `for any of them : ( $ at 0 )`: the string is `$`.
    fn for_of_strings(&mut self, quantifier: &str) -> String {
        self.booleans = false;
        let mut set = self.string_set();
        if self.booleans {
            // A tuple of booleans has no `$` to loop over.
            "them".clone_into(&mut set);
        }
        let body =
            *self
                .d
                .pick_ref(&["$", "# > 1", "@ < 1000", "! > 3", "$ at 0", "$ in (0..100)"]);
        format!("for {quantifier} of {set} : ( {body} )")
    }

    /// `for any i0 in (1..3) : ( i0 > 0 )`: a variable over a range, a tuple of
    /// integers or the count of a string.
    fn for_in_range(&mut self, quantifier: &str) -> String {
        let var = format!("i{}", self.loops.len());
        let range = choose!(self.d;
            1 => format!("(1..{})", 1 + self.d.below(9)),
            1 => format!("(0, {}, {})", self.d.below(5), 5 + self.d.below(50)),
            else 1 => self.string_count_range(),
        );
        self.loops.push(var.clone());
        let body = self.loop_body();
        self.loops.pop();
        format!("for {quantifier} {var} in {range} : ( {body} )")
    }

    /// `(1..#s)` over a string of the rule, `(1..3)` when it has none.
    fn string_count_range(&mut self) -> String {
        match self.string_with(None) {
            Some(at) => format!("(1..#{})", self.strings[at].name),
            None => "(1..3)".to_owned(),
        }
    }

    /// The body of a loop over integers: a comparison on the variable, or a string
    /// offset at it.
    fn loop_body(&mut self) -> String {
        let Some(var) = self.loops.last().cloned() else {
            return "true".to_owned();
        };
        choose!(self.d;
            1 => self.string_offset_body(&var),
            1 => format!("{var} % 2 == 0"),
            1 => format!("uint8({var}) != 0"),
            else 1 => format!("{var} < {}", self.small_int()),
        )
    }

    /// `@s[i0] < N` for a string of the rule, `i0 > 0` when it has none.
    fn string_offset_body(&mut self, var: &str) -> String {
        match self.string_with(None) {
            Some(at) => {
                let name = self.strings[at].name.clone();
                format!("@{name}[{var}] < {}", self.offset())
            }
            None => format!("{var} > 0"),
        }
    }

    /// `for any s in pe.sections : ( s.name == ".text" )`.
    fn array_loop(&mut self, quantifier: &str) -> Option<String> {
        let all: Vec<(String, String, usize)> = self
            .imports
            .iter()
            .filter_map(|name| self.modules().get(name).map(|m| (name.clone(), m)))
            .flat_map(|(name, module)| {
                module
                    .arrays
                    .iter()
                    .enumerate()
                    .map(move |(at, (path, _))| (name.clone(), path.clone(), at))
            })
            .collect();
        if all.is_empty() {
            return None;
        }
        let (module, path, at) = self.d.pick_ref(&all).clone();
        let fields = &self.modules().get(&module)?.arrays.get(at)?.1;
        let var = format!("e{}", self.loops.len());
        let (field, kind) = self.d.pick_ref(fields).clone();
        let condition = if kind == Kind::String {
            let value = self.text_value_plain();
            format!("{var}.{field} == \"{value}\"")
        } else {
            let compare = *self.d.pick_ref(&["==", "!=", "<", ">", ">="]);
            format!("{var}.{field} {compare} {}", self.small_int())
        };
        Some(format!(
            "for {quantifier} {var} in {module}.{path} : ( {condition} )"
        ))
    }

    /// A text value with nothing in it that a comparison with a module string would trip on.
    fn text_value_plain(&mut self) -> String {
        choose!(self.d;
            1 => String::new(),
            1 => ".text".to_owned(),
            1 => self.text_value(),
            else 1 => self.d.word().to_owned(),
        )
    }

    /// `uint16(0) == 0x5A4D`, `filesize < 2MB`, `entrypoint`-free forms.
    fn file_term(&mut self) -> String {
        let compare = *self.d.pick_ref(&["==", "!=", "<", "<=", ">", ">="]);
        // Index 5 and a false guard both write `filesize`, as the `match` did.
        choose!(self.d;
            1 => format!(
                "uint16(0) == 0x{}",
                ["5A4D", "4D5A", "5a4d"][self.d.below(3)]
            ),
            1 => format!("uint32(0) {compare} {}", self.int_expr()),
            1 => format!("filesize {compare} {}", self.size()),
            1 => self.reader_term(compare),
            1 if self.dialect.is_none() => self.wide_reader_term(compare),
            else 1 => format!("filesize {compare} {}", self.size()),
        )
    }

    /// `int16(N) < M`: a reader of the signed and big-endian forms every profile has.
    fn reader_term(&mut self, compare: &str) -> String {
        let reader = *self.d.pick_ref(&[
            "int8", "int16", "int32", "uint8be", "uint16be", "uint32be", "int16be",
        ]);
        format!(
            "{reader}({}) {compare} {}",
            self.small_int(),
            self.small_int()
        )
    }

    /// `float32(N) < M`: a reader only a raw `.yar` file has.
    fn wide_reader_term(&mut self, compare: &str) -> String {
        let reader = *self
            .d
            .pick_ref(&["uint64", "int64be", "float32", "float64be"]);
        format!(
            "{reader}({}) {compare} {}",
            self.small_int(),
            self.small_int()
        )
    }

    /// `1KB`, `2MB`, `4096`, `0x1000`.
    fn size(&mut self) -> String {
        choose!(self.d;
            1 => format!("{}KB", 1 + self.d.below(900)),
            1 => format!("{}MB", 1 + self.d.below(20)),
            1 => format!("0x{:X}", self.d.below(100_000)),
            else 1 => self.plain_size(),
        )
    }

    /// A decimal size, now and then (outside a profile) with a digit separator.
    fn plain_size(&mut self) -> String {
        let value = self.d.below(1_000_000);
        if self.dialect.is_none() && self.d.chance(1, 4) {
            // A digit separator: YARA-X only.
            format!("{}_{:03}", value / 1000 + 1, value % 1000)
        } else {
            value.to_string()
        }
    }

    /// A place in the file, as `at` and `in` take it: never negative, and a range
    /// in order.
    fn offset(&mut self) -> String {
        choose!(self.d;
            1 => format!("filesize - {}", self.d.below(4096)),
            1 => format!(
                "({} + {}) * {}",
                self.d.below(50),
                self.d.below(50),
                self.d.below(9)
            ),
            1 => format!("0x{:X}", self.d.below(0x10000)),
            else 2 => self.d.below(5000).to_string(),
        )
    }

    fn small_int(&mut self) -> String {
        choose!(self.d;
            1 => "0".to_owned(),
            1 => format!("0x{:X}", self.d.below(4096)),
            else 3 => self.d.below(100).to_string(),
        )
    }

    /// An integer expression: a literal, `filesize`, a count, arithmetic.
    fn int_expr(&mut self) -> String {
        choose!(self.d;
            1 => "filesize".to_owned(),
            1 => format!("filesize - {}", self.d.below(100)),
            1 => format!(
                "({} + {}) * {}",
                self.small_int(),
                self.small_int(),
                self.d.below(9)
            ),
            1 => format!("{} \\ {}", self.small_int(), 1 + self.d.below(9)),
            1 => format!("{} << {}", self.d.below(100), self.d.below(8)),
            1 => format!("~{} & 0xFF", self.d.below(100)),
            1 => format!("-{}", self.d.below(100)),
            1 => format!(
                "{} ^ {} | {}",
                self.d.below(9),
                self.d.below(9),
                self.d.below(9)
            ),
            else 1 => self.small_int(),
        )
    }

    /// A condition on a string a module gives, or a regexp.
    fn string_operator_term(&mut self) -> String {
        let operator = *weighted(
            &mut self.d,
            &[
                (3, "contains"),
                (2, "icontains"),
                (2, "startswith"),
                (1, "istartswith"),
                (2, "endswith"),
                (1, "iendswith"),
                (2, "iequals"),
                (2, "matches"),
                (1, "=="),
            ],
        );
        let left = self.string_source();
        if operator == "matches" {
            let atom = *self.d.pick_ref(REGEX_ATOMS);
            let flag = if self.d.flip() { "i" } else { "" };
            return format!("{left} matches /{}{atom}/{flag}", self.d.word());
        }
        let value = self.text_value_plain();
        format!("{left} {operator} \"{value}\"")
    }

    /// A string expression: a module's string member, a dictionary entry, a
    /// function's result, or a literal.
    fn string_source(&mut self) -> String {
        let imported: Vec<String> = self.imports.clone();
        let mut options: Vec<String> = Vec::new();
        for name in &imported {
            let Some(module) = self.modules().get(name) else {
                continue;
            };
            for path in &module.strings {
                options.push(format!("{name}.{path}"));
            }
            for path in &module.dicts {
                options.push(format!("{name}.{path}[\"{}\"]", self.d.word()));
            }
            for (path, fields) in &module.arrays {
                if let Some((field, _)) = fields.iter().find(|(_, k)| *k == Kind::String) {
                    options.push(format!("{name}.{path}[{}].{field}", self.d.below(3)));
                }
            }
        }
        if options.is_empty() || self.d.chance(1, 8) {
            return format!("\"{}\"", self.text_value_plain());
        }
        self.d.pick_ref(&options).clone()
    }

    /// A condition on an imported module: a field compared, a predicate called, a
    /// function called with the arguments of an overload.
    fn module_term(&mut self) -> String {
        if self.imports.is_empty() {
            return self.file_term();
        }
        let name = self.d.pick_ref(&self.imports.clone()).clone();
        let Some(module) = self.modules().get(&name) else {
            // A module nothing defines (a flaw): use it as written.
            return format!("{name}.is_dll() and {}", self.file_term());
        };
        let compare = *self.d.pick_ref(&["==", "!=", "<", "<=", ">", ">="]);
        choose!(self.d;
            1 if !module.integers.is_empty() => self.integer_term(&name, module, compare),
            1 if !module.booleans.is_empty() => self.boolean_term(&name, module),
            1 if !module.floats.is_empty() => self.float_term(&name, module, compare),
            1 if !module.strings.is_empty() || !module.arrays.is_empty() => self.string_operator_term(),
            else 2 => self.call_or_file_term(&name, module),
        )
    }

    /// `pe.number_of_sections > N`: an integer member compared.
    fn integer_term(&mut self, name: &str, module: &Module, compare: &str) -> String {
        let path = self.d.pick_ref(&module.integers).clone();
        format!("{name}.{path} {compare} {}", self.small_int())
    }

    /// `pe.is_32bit`: a boolean member, bare.
    fn boolean_term(&mut self, name: &str, module: &Module) -> String {
        let path = self.d.pick_ref(&module.booleans).clone();
        format!("{name}.{path}")
    }

    /// `math.entropy > 1.2`: a float member compared.
    fn float_term(&mut self, name: &str, module: &Module, compare: &str) -> String {
        let path = self.d.pick_ref(&module.floats).clone();
        format!(
            "{name}.{path} {compare} {}.{}",
            self.d.below(10),
            self.d.below(10)
        )
    }

    /// A call of one of the module's functions; a file condition for a module with none.
    fn call_or_file_term(&mut self, name: &str, module: &Module) -> String {
        if module.functions.is_empty() {
            self.file_term()
        } else {
            self.call_term(name, module)
        }
    }

    /// A call of one of the module's functions with the arguments of an overload.
    fn call_term(&mut self, name: &str, module: &Module) -> String {
        let (path, overloads) = self.d.pick_ref(&module.functions).clone();
        let (args, ret) = self.d.pick_ref(&overloads).clone();
        let written: Vec<String> = if self.flaws.take(Flaw::MissingArgument) {
            Vec::new()
        } else {
            args.chars().map(|letter| self.argument(letter)).collect()
        };
        let call = format!("{name}.{path}({})", written.join(", "));
        dispatch!(ret.as_str();
            "boolean" => call,
            "string" => self.string_call(&call),
            "float" => format!("{call} > {}.{}", self.d.below(8), self.d.below(10)),
            else => self.integer_call(&call),
        )
    }

    /// `call == "text"`.
    fn string_call(&mut self, call: &str) -> String {
        let value = self.text_value_plain();
        format!("{call} == \"{value}\"")
    }

    /// `call < N`, an integer result compared.
    fn integer_call(&mut self, call: &str) -> String {
        let compare = *self.d.pick_ref(&["==", "!=", "<", ">", ">=", "<="]);
        format!("{call} {compare} {}", self.small_int())
    }

    fn argument(&mut self, letter: char) -> String {
        let mut buffer = [0; 4];
        dispatch!(&*letter.encode_utf8(&mut buffer);
            "s" => format!("\"{}\"", self.text_value_plain()),
            "r" => format!("/{}{}/", self.d.word(), self.d.pick_ref(REGEX_ATOMS)),
            "f" => format!("{}.{}", self.d.below(8), self.d.below(10)),
            else => self.integer_argument(),
        )
    }

    /// `0`, `filesize` or a small integer.
    fn integer_argument(&mut self) -> String {
        choose!(self.d;
            1 => "0".to_owned(),
            1 => "filesize".to_owned(),
            else 2 => self.small_int(),
        )
    }

    /// `defined pe.number_of_sections`, `defined filesize`.
    fn defined_term(&mut self) -> String {
        let imported = self.imports.clone();
        let integers: Vec<String> = imported
            .iter()
            .filter_map(|n| self.modules().get(n).map(|m| (n, m)))
            .flat_map(|(n, m)| m.integers.iter().map(move |p| format!("{n}.{p}")))
            .collect();
        if integers.is_empty() {
            return "defined filesize".to_owned();
        }
        format!("defined {}", self.d.pick_ref(&integers))
    }

    /// `with n = expr : ( n > 3 )`: YARA-X only.
    fn with_term(&mut self) -> String {
        if self.dialect.is_some() {
            return self.file_term();
        }
        let var = format!("w{}", self.loops.len());
        let value = self.small_int();
        let compare = *self.d.pick_ref(&["==", "<", ">"]);
        format!(
            "with {var} = {value}, {var}2 = {} : ( {var} {compare} {var}2 )",
            self.small_int()
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the walk keeps of members the catalogue may hold tomorrow: no
    /// dictionary today has values other than strings, so no census draw tells
    /// the dictionary's guard from `true`.
    #[test]
    fn the_walk_keeps_scalars_structures_arrays_of_structures_and_dictionaries_of_strings() {
        let member = |path: &str, kind: Kind, element: Option<Kind>| Member {
            module: "m".to_owned(),
            path: path.to_owned(),
            kind,
            element,
            doc: None,
            overloads: Vec::new(),
        };
        let members = [
            member("n", Kind::Integer, None),
            member("s", Kind::Struct, None),
            member("s.f", Kind::Float, None),
            member("list", Kind::Array, Some(Kind::Integer)),
            member("rows", Kind::Array, Some(Kind::Struct)),
            member("rows[].id", Kind::Integer, None),
            member("rows[].at", Kind::String, None),
            member("rows[].ok", Kind::Boolean, None),
            member("names", Kind::Dict, Some(Kind::String)),
            member("sizes", Kind::Dict, Some(Kind::Integer)),
        ];
        let children = |path: &str| {
            members
                .iter()
                .filter(|m| opentide_yara::catalog::parent_of(&m.path) == path)
                .cloned()
                .collect()
        };
        let keywords = ["at".to_owned()].into();
        let mut module = Module::default();
        collect(&children, &keywords, "", &mut module);
        assert_eq!(module.integers, ["n"]);
        assert_eq!(module.floats, ["s.f"]);
        assert_eq!(
            module.arrays,
            [("rows".to_owned(), vec![("id".to_owned(), Kind::Integer)])]
        );
        assert_eq!(module.dicts, ["names"]);
    }

    /// No member the walk reaches today is an element's or a key's, so no census
    /// draw tells this filter from a weaker one: it is held here.
    #[test]
    fn a_member_is_written_by_its_path_unless_an_element_a_key_or_a_keyword() {
        let keywords: std::collections::BTreeSet<String> =
            ["filesize", "at"].map(String::from).into();
        assert!(writable("pe.number_of_sections", &keywords));
        assert!(writable("console.log", &keywords));
        assert!(!writable("pe.sections[]", &keywords));
        assert!(!writable("pe.version_info{}", &keywords));
        assert!(!writable("macho.segments[].filesize", &keywords));
        assert!(!writable("x.at", &keywords));
        assert!(!writable("filesize[]", &keywords));
    }

    /// Every alternative of every `choose!` and `dispatch!` of this file is
    /// written, under each profile and with none (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("yara.rs"),
            0x9147_ea8e_0825_ffd8,
            |written| {
                for dialect in [None, Some(Dialect::Harfanglab), Some(Dialect::Bitdefender)] {
                    for bytes in crate::generate::query::tests::buffers(3_000, 0x3165) {
                        written.add(&rule(&mut Unstructured::new(&bytes), dialect));
                    }
                }
            },
        );
    }

    /// What `f` writes over 600 files drawn with no imports.
    fn written(f: impl Fn(&mut File<'_, '_>) -> String) -> Vec<String> {
        crate::generate::query::tests::buffers(600, 0x3165)
            .iter()
            .map(|b| with_file(b, &[], |file| f(file)))
            .collect()
    }

    /// The integers of `text` written as `<low>-<high>` after `open`.
    fn ranges(text: &str, open: char, close: char) -> (usize, usize) {
        let inner = text
            .trim_start_matches(|c| c != open)
            .trim_start_matches(open)
            .split(close)
            .next()
            .unwrap_or_default();
        let (low, high) = inner.split_once('-').unwrap_or_default();
        (low.parse().unwrap_or(usize::MAX), high.parse().unwrap_or(0))
    }

    #[test]
    fn yara_the_last_rule_has_no_modifier_and_an_earlier_one_may() {
        let mut earlier = 0;
        for b in crate::generate::query::tests::buffers(600, 0x3165) {
            let text = rule(&mut Unstructured::new(&b), None);
            let headers: Vec<&str> = text
                .lines()
                .filter(|l| l.contains("rule ") && l.trim_end().ends_with('{'))
                .collect();
            let (last, rest) = headers.split_last().expect("a rule");
            assert!(
                !last.contains("private rule") && !last.contains("global rule"),
                "{text}"
            );
            earlier += rest
                .iter()
                .filter(|l| l.contains("private rule") || l.contains("global rule"))
                .count();
        }
        assert!(earlier > 0, "a modifier on an earlier rule");
    }

    #[test]
    fn yara_xor_modifiers_write_a_key_or_a_range_of_keys() {
        let (mut bare, mut key, mut range, mut high) = (0, 0, 0, 0);
        for text in written(|file| file.xor_modifiers()) {
            assert!(text.starts_with(" xor"), "{text:?}");
            if text.starts_with(" xor(0x") {
                high += 1;
            } else if text.starts_with(" xor(") && text.contains('-') {
                let (low, top) = ranges(&text, '(', ')');
                assert!(low <= top && top < 200, "{text:?}");
                range += 1;
            } else if text.starts_with(" xor(") {
                key += 1;
            } else {
                bare += 1;
            }
        }
        assert!(bare > 0 && key > 0 && range > 0 && high > 0);
    }

    #[test]
    fn yara_an_xor_range_runs_up_from_its_low_end_by_less_than_a_hundred() {
        for text in written(|file| file.xor_range()) {
            let (low, high) = ranges(&text, '(', ')');
            assert!(text.starts_with(" xor("), "{text}");
            assert!(low < 100 && low <= high && high - low < 100, "{text}");
        }
    }

    #[test]
    fn yara_a_hex_byte_is_two_digits_or_wildcards() {
        let (mut full, mut any, mut nibble) = (0, 0, 0);
        for text in written(|file| file.hex_byte()) {
            assert!(
                text.len() == 2 && text.chars().all(|c| c.is_ascii_hexdigit() || c == '?'),
                "{text:?}"
            );
            match text.matches('?').count() {
                0 => full += 1,
                1 => nibble += 1,
                _ => any += 1,
            }
        }
        assert!(full > 0 && any > 0 && nibble > 0);
    }

    #[test]
    fn yara_a_hex_jump_is_bracketed_and_a_range_of_one_runs_up() {
        for text in written(|file| file.hex_jump()) {
            assert!(text.starts_with('[') && text.ends_with(']'), "{text:?}");
        }
        for text in written(|file| file.hex_jump_range()) {
            let (low, high) = ranges(&text, '[', ']');
            assert!(
                (1..=8).contains(&low) && low <= high && high - low < 8,
                "{text}"
            );
        }
    }

    #[test]
    fn yara_a_hex_alternative_has_two_or_three_branches_of_bytes() {
        let mut counts = [0; 2];
        for text in written(|file| file.hex_alternative()) {
            let inner = text
                .strip_prefix("( ")
                .and_then(|t| t.strip_suffix(" )"))
                .unwrap_or_else(|| panic!("{text:?}"));
            let branches: Vec<&str> = inner.split(" | ").collect();
            assert!((2..=3).contains(&branches.len()), "{text:?}");
            assert!(branches.iter().all(|b| !b.is_empty()), "{text:?}");
            counts[branches.len() - 2] += 1;
        }
        assert!(counts.iter().all(|n| *n > 0), "{counts:?}");
    }

    #[test]
    fn yara_a_hex_branch_starts_with_a_byte_and_has_up_to_two_more_parts() {
        let mut lengths = [0; 4];
        for text in written(|file| file.hex_branch()) {
            let parts = text.split(' ').count();
            assert!(!text.is_empty() && parts <= 3, "{text:?}");
            lengths[parts] += 1;
        }
        assert!(lengths[1] > 0 && lengths[3] > 0, "{lengths:?}");
    }

    /// What `f` writes over 600 files that hold one string, `s0`, and `dialect`.
    fn written_with_string(
        dialect: Option<Dialect>,
        f: impl Fn(&mut File<'_, '_>) -> String,
    ) -> Vec<String> {
        crate::generate::query::tests::buffers(600, 0x3165)
            .iter()
            .map(|b| {
                with_file(b, &[], |file| {
                    file.dialect = dialect;
                    file.strings.push(Str {
                        name: "s0".to_owned(),
                        hex: false,
                    });
                    file.used.push(false);
                    f(file)
                })
            })
            .collect()
    }

    #[test]
    fn yara_a_negation_and_a_string_range_and_a_count_are_written_whole() {
        for text in written(|file| file.negated_term()) {
            assert!(text.starts_with("not ") && text.len() > 4, "{text:?}");
        }
        for text in written_with_string(None, |file| file.string_in_range("s0")) {
            assert!(text.starts_with("$s0 in ("), "{text:?}");
            let (low, high) = text
                .trim_start_matches("$s0 in (")
                .trim_end_matches(')')
                .split_once("..")
                .expect("a range");
            let (low, high): (usize, usize) = (low.parse().unwrap(), high.parse().unwrap());
            assert!(low < 1000 && low <= high && high - low < 5000, "{text}");
        }
        let mut forms = [0; 3];
        for text in written_with_string(None, |file| file.count_term()) {
            let at = ["#s0 ", "@s0", "!s0"]
                .iter()
                .position(|head| text.starts_with(head))
                .unwrap_or_else(|| panic!("{text:?}"));
            forms[at] += 1;
        }
        assert!(forms.iter().all(|n| *n > 0), "{forms:?}");
    }

    #[test]
    fn yara_an_of_takes_at_and_in_only_without_booleans_or_a_percentage() {
        let file_for = |booleans: bool| {
            with_file(&[0; 8], &[], |file| {
                file.booleans = booleans;
                (file.tail_allowed("any"), file.tail_allowed("50%"))
            })
        };
        assert_eq!(file_for(false), (true, false));
        assert_eq!(file_for(true), (false, false));
        for text in written(|file| file.of_in_range()) {
            let (low, high) = ranges(&text.replace("..", "-"), '(', ')');
            assert!(text.starts_with(" in ("), "{text:?}");
            assert!(low < 1000 && low <= high && high - low < 5000, "{text}");
        }
    }

    #[test]
    fn yara_a_count_range_names_a_string_or_falls_back_to_three() {
        assert!(
            written(|file| file.string_count_range())
                .iter()
                .all(|text| text == "(1..3)")
        );
        let texts = written_with_string(None, |file| file.string_count_range());
        assert!(texts.iter().all(|text| text == "(1..#s0)"), "{texts:?}");
    }

    #[test]
    fn yara_readers_name_a_function_and_two_integers() {
        for (texts, readers) in [
            (
                written(|file| file.reader_term("<")),
                &[
                    "int8", "int16", "int32", "uint8be", "uint16be", "uint32be", "int16be",
                ][..],
            ),
            (
                written(|file| file.wide_reader_term(">=")),
                &["uint64", "int64be", "float32", "float64be"][..],
            ),
        ] {
            for text in &texts {
                let reader = readers
                    .iter()
                    .find(|reader| text.starts_with(&format!("{reader}(")))
                    .unwrap_or_else(|| panic!("{text:?}"));
                assert!(
                    text.contains(") ") && text.len() > reader.len() + 5,
                    "{text}"
                );
            }
            let names: std::collections::BTreeSet<&str> =
                texts.iter().filter_map(|t| t.split('(').next()).collect();
            assert_eq!(names.len(), readers.len(), "{names:?}");
        }
    }

    #[test]
    fn yara_a_size_has_a_unit_or_is_a_number_and_a_separator_is_for_raw_files_only() {
        let sizes = written(|file| file.size());
        assert!(sizes.iter().any(|t| t.ends_with("KB")));
        assert!(sizes.iter().any(|t| t.ends_with("MB")));
        assert!(sizes.iter().any(|t| t.starts_with("0x")));
        assert!(sizes.iter().all(|t| !t.is_empty()));
        let raw = written(|file| file.plain_size());
        let separated = raw.iter().filter(|t| t.contains('_')).count();
        assert!(separated > 0 && separated < raw.len(), "{separated}");
        assert!(
            raw.iter()
                .all(|t| t.chars().all(|c| c.is_ascii_digit() || c == '_'))
        );
        for dialect in [Dialect::Harfanglab, Dialect::Bitdefender] {
            for text in written_with_string(Some(dialect), |file| file.plain_size()) {
                assert!(
                    !text.is_empty() && text.chars().all(|c| c.is_ascii_digit()),
                    "{text}"
                );
            }
        }
    }

    #[test]
    fn yara_calls_are_compared_to_text_or_an_integer_and_arguments_are_integers() {
        for text in written(|file| file.string_call("f()")) {
            assert!(text.starts_with("f() == \""), "{text:?}");
        }
        let mut compares = std::collections::BTreeSet::new();
        for text in written(|file| file.integer_call("f()")) {
            let rest = text
                .strip_prefix("f() ")
                .unwrap_or_else(|| panic!("{text:?}"));
            let (compare, number) = rest.split_once(' ').expect("a number");
            assert!(!number.is_empty(), "{text:?}");
            compares.insert(compare.to_owned());
        }
        assert_eq!(compares.len(), 6, "{compares:?}");
        let arguments = written(|file| file.integer_argument());
        assert!(arguments.iter().all(|t| !t.is_empty()));
        assert!(arguments.iter().any(|t| t == "0"));
        assert!(arguments.iter().any(|t| t == "filesize"));
        assert!(arguments.iter().any(|t| t.len() > 1 && t != "filesize"));
    }

    #[test]
    fn yara_unescaped_len_reads_each_escape_as_one_byte() {
        assert_eq!(unescaped_len("abc"), 3);
        assert_eq!(unescaped_len("\\x41"), 1);
        assert_eq!(unescaped_len("a\\x41b"), 3);
        assert_eq!(unescaped_len("\\\""), 1);
        assert_eq!(unescaped_len("\\n"), 1);
        assert_eq!(unescaped_len("\u{e9}"), 2);
        assert_eq!(unescaped_len("\\xa"), 1);
    }

    #[test]
    fn yara_array_fields_are_plain_integers_and_strings_that_are_no_keyword() {
        let catalog = Catalog::cached();
        let mut fields = 0;
        for (name, module) in modules(None) {
            for (path, members) in &module.arrays {
                for (leaf, kind) in members {
                    fields += 1;
                    let at = format!("{name}.{path}[].{leaf}");
                    assert!(matches!(kind, Kind::Integer | Kind::String), "{at}");
                    assert!(!leaf.contains(['[', '{']), "{at}");
                    assert!(!catalog.keywords.contains(leaf.as_str()), "{at}");
                }
            }
        }
        assert!(fields > 10, "array fields read: {fields}");
    }

    #[test]
    fn yara_catalog_overloads_never_take_a_bool_or_an_optional_argument() {
        let mut functions = 0;
        for (name, module) in modules(None) {
            for (path, overloads) in &module.functions {
                assert!(!overloads.is_empty(), "{name}.{path}");
                for (args, _) in overloads {
                    functions += 1;
                    assert!(
                        !args.contains('?') && !args.contains('b'),
                        "{name}.{path}({args})"
                    );
                }
            }
        }
        assert!(functions > 20, "overloads read: {functions}");
    }

    #[test]
    fn yara_string_operators_read_string_members_of_an_array() {
        let integers: Vec<(String, String)> = modules(None)
            .iter()
            .flat_map(|(name, module)| {
                module.arrays.iter().flat_map(move |(path, fields)| {
                    fields
                        .iter()
                        .filter(|(_, kind)| *kind != opentide_yara::catalog::Kind::String)
                        .map(move |(field, _)| (format!("{name}.{path}"), field.clone()))
                })
            })
            .collect();
        let strings = modules(None)
            .iter()
            .flat_map(|(name, module)| {
                module.arrays.iter().flat_map(move |(path, fields)| {
                    fields
                        .iter()
                        .filter(|(_, kind)| *kind == opentide_yara::catalog::Kind::String)
                        .map(move |(field, _)| format!("{name}.{path}[{{}}].{field}"))
                })
            })
            .collect::<Vec<_>>();
        assert!(!integers.is_empty() && !strings.is_empty());
        let all = crate::generate::query::constructs::texts(6_000, |u| rule(u, None));
        let mut read = 0;
        for text in &all {
            for line in text.lines() {
                for operator in [" contains ", " icontains ", " startswith ", " endswith "] {
                    let Some((left, _)) = line.split_once(operator) else {
                        continue;
                    };
                    for (array, field) in &integers {
                        assert!(
                            !left.trim_end().ends_with(&format!("].{field}"))
                                || !left.contains(array.as_str()),
                            "an integer member {array}[].{field} read as a string: {line}"
                        );
                    }
                    if strings.iter().any(|s| {
                        let (head, tail) = s.split_once("[{}]").unwrap_or((s, ""));
                        left.contains(head) && left.trim_end().ends_with(tail)
                    }) {
                        read += 1;
                    }
                }
            }
        }
        assert!(read > 0, "a string member of an array read as a string");
    }

    /// A file over `imports`, as `rule` starts one, to call one of its terms.
    fn with_file<T>(buffer: &[u8], imports: &[&str], f: impl FnOnce(&mut File<'_, '_>) -> T) -> T {
        let mut u = Unstructured::new(buffer);
        let mut file = File {
            d: Draw::new(&mut u),
            flaws: Flaws::draw(&mut Draw::new(&mut Unstructured::new(&[0; 8])), 0),
            dialect: None,
            ascii_only: false,
            imports: imports.iter().map(|m| (*m).to_owned()).collect(),
            rules: Vec::new(),
            strings: Vec::new(),
            used: Vec::new(),
            loops: Vec::new(),
            depth: Depth::new(3),
            booleans: false,
            yara_x_slip: false,
        };
        f(&mut file)
    }

    const OPERATORS: [&str; 8] = [
        " contains \"",
        " icontains \"",
        " startswith \"",
        " istartswith \"",
        " endswith \"",
        " iendswith \"",
        " iequals \"",
        " matches /",
    ];

    fn module_terms(module: &str) -> Vec<String> {
        crate::generate::query::tests::buffers(400, 0x3165)
            .iter()
            .map(|b| with_file(b, &[module], |file| file.module_term()))
            .collect()
    }

    #[test]
    fn yara_module_terms_write_string_operators_only_for_modules_with_strings_or_arrays() {
        let mut checked = (0, 0, 0);
        for (name, module) in modules(None) {
            let terms = module_terms(name);
            let operators = terms
                .iter()
                .filter(|t| OPERATORS.iter().any(|o| t.contains(o)))
                .count();
            match (module.strings.is_empty(), module.arrays.is_empty()) {
                (true, true) => {
                    assert_eq!(operators, 0, "{name}: {terms:?}");
                    checked.0 += 1;
                }
                (false, true) => {
                    assert!(operators > 0, "{name}: strings only");
                    checked.1 += 1;
                }
                (true, false) => {
                    assert!(operators > 0, "{name}: arrays only");
                    checked.2 += 1;
                }
                (false, false) => assert!(operators > 0, "{name}"),
            }
        }
        assert!(checked.0 > 0 && checked.2 > 0, "{checked:?}");
    }

    #[test]
    fn yara_module_terms_compare_an_integer_and_write_a_boolean_bare() {
        let (mut integers, mut booleans) = (0, 0);
        for (name, module) in modules(None) {
            let terms = module_terms(name);
            for path in &module.integers {
                let head = format!("{name}.{path} ");
                integers += terms.iter().filter(|t| t.starts_with(&head)).count();
            }
            for path in &module.booleans {
                let bare = format!("{name}.{path}");
                booleans += terms.iter().filter(|t| **t == bare).count();
            }
        }
        assert!(integers > 0 && booleans > 0, "{integers} {booleans}");
    }

    #[test]
    fn yara_for_terms_over_strings_need_a_string() {
        let buffers = crate::generate::query::tests::buffers(600, 0x3165);
        let mut of_terms = 0;
        for b in &buffers {
            let term = with_file(b, &[], |file| file.for_term());
            assert!(
                !(term.contains(" of ") && term.starts_with("for ")),
                "{term}"
            );
        }
        for b in &buffers {
            let term = with_file(b, &[], |file| {
                file.strings.push(Str {
                    name: "s0".to_owned(),
                    hex: false,
                });
                file.used.push(false);
                file.for_term()
            });
            if term.contains(" of ") {
                of_terms += 1;
            }
        }
        assert!(of_terms > 0, "a loop over strings");
    }
}
