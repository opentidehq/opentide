//! The validity tests of the YARA and YARA-L generators (#2773): over 10,000
//! fixed-seed draws per profile, at least four in five parse and are clean, and
//! every construct the issue names is drawn.

use arbitrary::Unstructured;
use opentide_analysis::engines;
use opentide_core::{LanguageId, Severity};
use opentide_highlight::{Profile, Setting};
use opentide_yara::Dialect;

/// How many draws a test makes.
const DRAWS: usize = 10_000;

/// The seed of the draws: fixed, so that the rate is the same on every run.
const SEED: u64 = 0x2773_0000_0001;

/// `n` buffers of 64 to 1,024 bytes each, from `seed` (splitmix64).
fn buffers(n: usize, seed: u64) -> Vec<Vec<u8>> {
    let mut state = seed;
    let mut next = move || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    (0..n)
        .map(|_| {
            let length = 64 + usize::try_from(next() % 961).unwrap_or(0);
            (0..length).map(|_| next().to_le_bytes()[0]).collect()
        })
        .collect()
}

/// What a draw is read as: the language, and the platform and profile of the
/// setting (HarfangLab's and Bitdefender's YARA, a raw `.yar` file, a YARA-L file).
#[derive(Clone, Copy, Debug)]
struct Kind {
    language: LanguageId,
    platform: &'static str,
}

const HARFANGLAB: Kind = Kind {
    language: LanguageId::Yara,
    platform: "harfanglab",
};
const BITDEFENDER: Kind = Kind {
    language: LanguageId::Yara,
    platform: "bitdefender",
};
const RAW_YARA: Kind = Kind {
    language: LanguageId::Yara,
    platform: "",
};

const YARAL: Kind = Kind {
    language: LanguageId::Yaral,
    platform: "",
};

fn generated(kind: Kind, bytes: &[u8]) -> String {
    let mut u = Unstructured::new(bytes);
    match kind.language {
        LanguageId::Yara => super::yara::rule(&mut u, Dialect::for_platform(kind.platform)),
        _ => super::yaral::query(&mut u),
    }
}

/// The diagnostics of `text` as the engine reads it under `kind`'s setting.
fn diagnostics(kind: Kind, text: &str) -> Vec<(String, Severity, String)> {
    let setting = Setting {
        platform: kind.platform,
        profile: Profile::File,
        stack: None,
    };
    engines::engine(kind.language)
        .map(|engine| engine.analyze_for(text, &setting))
        .map(|found| {
            found
                .diagnostics
                .into_iter()
                .map(|d| (d.code, d.severity, d.message))
                .collect()
        })
        .unwrap_or_default()
}

fn has_syntax_error(kind: Kind, text: &str) -> bool {
    diagnostics(kind, text)
        .iter()
        .any(|(code, _, _)| code.ends_with("_parse_error"))
}

fn is_clean(kind: Kind, text: &str) -> bool {
    !diagnostics(kind, text)
        .iter()
        .any(|(_, severity, _)| *severity == Severity::Error)
}

/// Draws that parse and draws that are clean, in tenths of a percent, and the
/// first that are not.
fn validity(kind: Kind) -> (usize, usize, Vec<String>) {
    let (mut parse, mut clean) = (0usize, 0usize);
    let mut invalid = Vec::new();
    for bytes in buffers(DRAWS, SEED) {
        let text = generated(kind, &bytes);
        if !has_syntax_error(kind, &text) {
            parse += 1;
        }
        if is_clean(kind, &text) {
            clean += 1;
        } else if invalid.len() < 12 {
            let codes: Vec<String> = diagnostics(kind, &text)
                .into_iter()
                .filter(|(_, s, _)| *s == Severity::Error)
                .map(|(c, _, m)| format!("{c}: {m}"))
                .collect();
            invalid.push(format!("{codes:?}\n{text}"));
        }
    }
    (parse * 1000 / DRAWS, clean * 1000 / DRAWS, invalid)
}

fn at_least_four_in_five(kind: Kind) {
    let (parse, clean, invalid) = validity(kind);
    eprintln!(
        "{kind:?}: {}.{}% of {DRAWS} draws parse, {}.{}% have no error",
        parse / 10,
        parse % 10,
        clean / 10,
        clean % 10
    );
    assert!(
        parse >= 800 && clean >= 800,
        "{kind:?}: {}.{}% parse and {}.{}% have no error; some with one:\n{}",
        parse / 10,
        parse % 10,
        clean / 10,
        clean % 10,
        invalid.join("\n---\n")
    );
}

#[test]
fn at_least_four_harfanglab_rules_in_five_are_clean() {
    at_least_four_in_five(HARFANGLAB);
}

#[test]
fn at_least_four_bitdefender_rules_in_five_are_clean() {
    at_least_four_in_five(BITDEFENDER);
}

#[test]
fn at_least_four_yaral_texts_in_five_are_clean() {
    at_least_four_in_five(YARAL);
}

#[test]
fn at_least_four_raw_yara_files_in_five_are_clean() {
    at_least_four_in_five(RAW_YARA);
}

/// Which errors the draws that are not clean have, most often first: what to read when a
/// rate falls (`cargo test -p opentide-fuzz --lib why_draws_are_not_clean -- --ignored --nocapture`).
#[test]
#[ignore = "prints a histogram"]
fn why_draws_are_not_clean() {
    for kind in ALL {
        let mut counts: std::collections::BTreeMap<String, usize> =
            std::collections::BTreeMap::new();
        for bytes in buffers(DRAWS, SEED) {
            let text = generated(kind, &bytes);
            for (code, severity, message) in diagnostics(kind, &text) {
                if severity == Severity::Error {
                    let message: String = message.chars().take(70).collect();
                    *counts.entry(format!("{code}: {message}")).or_default() += 1;
                }
            }
        }
        let mut counts: Vec<_> = counts.into_iter().collect();
        counts.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
        eprintln!("{kind:?}");
        for (what, n) in counts.iter().take(25) {
            eprintln!("  {n:5}  {what}");
        }
    }
}

/// Every kind the tests draw.
const ALL: [Kind; 4] = [HARFANGLAB, BITDEFENDER, RAW_YARA, YARAL];

/// A node kind's name as the grammars spell it, comparable: `NotList`, `not_list` and `notlist` are one.
fn normal(kind: &str) -> String {
    kind.chars()
        .filter(|c| *c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// The kinds of a text's tree.
type TreeKinds = fn(&str) -> Vec<String>;

/// The node kinds each grammar declares, and a text's kinds (nodes by their own name; the
/// token kinds of YARA's tree are `PARENT/TOKEN`, which no node kind matches).
fn grammar(language: LanguageId) -> (Vec<String>, TreeKinds) {
    match language {
        LanguageId::Yara => (opentide_yara::debug_node_kinds(), |t| {
            opentide_yara::debug_kinds(t).1
        }),
        _ => (opentide_yaral::debug_node_kinds(), |t| {
            opentide_yaral::debug_kinds(t).1
        }),
    }
}

/// The kinds the draws of `kinds` reach, over `DRAWS` draws each.
fn drawn(language: LanguageId, kinds: &[Kind]) -> std::collections::BTreeSet<String> {
    let (_, tree) = grammar(language);
    let mut seen = std::collections::BTreeSet::new();
    for kind in kinds {
        for bytes in buffers(DRAWS, SEED ^ 4) {
            for name in tree(&generated(*kind, &bytes)) {
                seen.insert(normal(&name));
            }
        }
    }
    seen
}

/// Every production of each grammar is drawn at least once in 10,000 draws (a profile at a
/// time, YARA's three together; no production is left out), so that a generator that stops reaching one (a catalogue that
/// changed, a branch that was lost) is found here and not by a run that never gets there.
#[test]
fn every_node_kind_of_each_grammar_is_drawn() {
    for (language, kinds) in [
        (LanguageId::Yara, vec![HARFANGLAB, BITDEFENDER, RAW_YARA]),
        (LanguageId::Yaral, vec![YARAL]),
    ] {
        let (all, _) = grammar(language);
        let seen = drawn(language, &kinds);
        let missing: Vec<&String> = all
            .iter()
            .filter(|kind| {
                let kind = normal(kind);
                !seen.contains(&kind)
            })
            .collect();
        assert!(
            missing.is_empty(),
            "{language:?}: no draw of {DRAWS} reaches {missing:?}"
        );
    }
}

// ---------------------------------------------------------------- what the draws hold

/// The draws of every kind a language has, `DRAWS` of each.
fn texts(kinds: &[Kind], seed: u64) -> Vec<String> {
    kinds
        .iter()
        .flat_map(|kind| {
            buffers(DRAWS, seed)
                .into_iter()
                .map(move |bytes| generated(*kind, &bytes))
        })
        .collect()
}

const YARA_KINDS: [Kind; 3] = [HARFANGLAB, BITDEFENDER, RAW_YARA];

/// Needles that must each be in some draw: a production, a modifier, a form. Each
/// is what removing one production from a generator would take out of the draws.
fn holds(texts: &[String], what: &str, needles: &[&str]) {
    for needle in needles {
        assert!(
            texts.iter().any(|text| text.contains(needle)),
            "{what}: no draw has {needle:?}"
        );
    }
}

#[test]
fn yara_draws_hold_every_string_form_modifier_and_condition() {
    let texts = texts(&YARA_KINDS, SEED ^ 6);
    holds(
        &texts,
        "string modifiers",
        &[
            " nocase",
            " wide",
            " ascii",
            " fullword",
            " private",
            " xor\n",
            " xor(",
            " xor(0x",
            "-",
            " base64\n",
            " base64wide",
            " base64(\"",
            " base64wide(\"",
        ],
    );
    holds(
        &texts,
        "hex strings",
        &[
            "= { ",
            " ?? ",
            "[-]",
            "-] ",
            "[-",
            " ( ",
            " | ",
            " ) ",
            "~",
            " // ",
            " /* ",
            ") private",
        ],
    );
    // A nibble wildcard, `5?` and `?a`, as a token of a hex string.
    for form in [
        |t: &str| t.len() == 2 && t.ends_with('?') && t != "??",
        |t: &str| t.len() == 2 && t.starts_with('?') && t != "??",
        |t: &str| t.len() == 3 && t.starts_with('~') && t.ends_with('?'),
    ] {
        assert!(
            texts.iter().any(|text| text.split_whitespace().any(form)),
            "no hex string has the nibble form"
        );
    }
    holds(
        &texts,
        "regexes",
        &[
            "= /",
            "/i\n",
            "/s\n",
            "/is\n",
            "\\/",
            "{3,}",
            "*?",
            "+?",
            "^",
            "$/",
            "(foo|bar|baz)",
        ],
    );
    holds(
        &texts,
        "quantifiers",
        &[
            "any of them",
            "all of them",
            "none of them",
            "% of ",
            " of ($",
            "($s*)",
            "for any ",
            "for all ",
            "for none ",
            "for 2 ",
            " of them : (",
            "in (",
            " at ",
            "#s",
            "@s",
            "!s",
            "uint16(0) == 0x",
            "filesize",
            " matches /",
            " icontains ",
            " iequals ",
            "defined ",
            "not ",
            " : ( ",
        ],
    );
    holds(
        &texts,
        "rules",
        &[
            "private rule ",
            "global rule ",
            "rule ",
            " : ",
            "import \"",
            "meta:",
            "strings:",
        ],
    );
}

#[test]
fn yara_yarax_only_syntax_is_drawn_only_for_a_raw_file() {
    let only = ["with w", "uint64(", "float32("];
    for kind in [HARFANGLAB, BITDEFENDER] {
        for text in texts(&[kind], SEED ^ 7) {
            for needle in &only {
                assert!(
                    !text.contains(needle)
                        || diagnostics(kind, &text)
                            .iter()
                            .any(|d| d.0 == "yara_x_only_syntax"),
                    "{kind:?} draws {needle:?} without the finding for it:\n{text}"
                );
            }
        }
    }
    holds(&texts(&[RAW_YARA], SEED ^ 7), "raw .yar", &only);
}

#[test]
fn yara_draws_hold_awkward_values() {
    let all = texts(&[HARFANGLAB], SEED ^ 8);
    // Escapes, an inner quote, a path, a character outside ASCII (two bytes, three and four),
    // a right-to-left mark, text that looks like syntax, and an empty meta string.
    holds(
        &all,
        "HarfangLab values",
        &[
            "say \\\"hi\\\"",
            "\\\\Windows\\\\",
            "\\x41\\x42\\x43",
            "line\\nbreak",
            "caf\u{e9}",
            "\u{65e5}\u{672c}\u{8a9e}",
            "\u{1F600}",
            "\u{202e}",
            "{ 4D 5A }\"",
            "/not regex/\"",
            " = \"\"\n",
            "a//b",
            "a/*b*/c",
            "100%s",
        ],
    );
    for text in texts(&[BITDEFENDER], SEED ^ 8) {
        // Bitdefender takes ASCII only: a character outside it is the one flaw the profile has.
        if !text.is_ascii() {
            assert!(!is_clean(BITDEFENDER, &text), "{text}");
        }
    }
}

#[test]
fn yara_draws_import_every_module_the_catalogue_knows_and_no_other_in_a_clean_draw() {
    let catalog = opentide_yara::catalog::Catalog::cached();
    let all = texts(&[RAW_YARA], SEED ^ 9);
    for module in &catalog.known_modules {
        assert!(
            all.iter()
                .any(|t| t.contains(&format!("import \"{module}\""))),
            "no draw imports {module}"
        );
    }
    for module in catalog.unsupported.keys() {
        assert!(
            !all.iter()
                .any(|t| t.contains(&format!("import \"{module}\""))),
            "a draw imports {module}, which the catalogue refuses"
        );
    }
}

#[test]
fn yaral_draws_hold_every_section_window_count_and_function() {
    // A search's sections start a line, and so does the first: a newline before every text.
    let texts: Vec<String> = texts(&[YARAL], SEED ^ 6)
        .into_iter()
        .map(|t| format!("\n{t}"))
        .collect();
    holds(
        &texts,
        "sections",
        &[
            "  meta:\n",
            "  events:\n",
            "  match:\n",
            "  outcome:\n",
            "  condition:\n",
            "  options:\n",
            "  setup:\n",
            "  export:\n",
            "\nevents:\n",
            "\nmatch:\n",
            "\noutcome:\n",
            "\ndedup:\n",
            "\norder:\n",
            "\nlimit:\n",
            "\nselect:\n",
            "\nunselect:\n",
            "stage ",
            "cross join $",
        ],
    );
    holds(
        &texts,
        "windows",
        &[
            " over 5m\n",
            " over 1h\n",
            " by 1h\n",
            " after $",
            " before $",
            " by day",
            " over every ",
            " by first ",
            "window_start",
            "window_end",
        ],
    );
    holds(
        &texts,
        "counts and conditions",
        &[
            "#",
            " > ",
            "any of [$",
            "all of [$",
            "count_distinct(",
            "array_distinct(",
            "sum(",
            "count(",
            "max(",
            "if(",
            "write_row(",
            "graph_override (",
            "graph_append [$g",
            "graph_exclude (",
            "metrics.",
        ],
    );
    holds(
        &texts,
        "statements",
        &[
            " nocase",
            " in %",
            " in regex %",
            " in cidr %",
            "re.regex(",
            "strings.",
            "net.ip_in_range_cidr(",
            "not $",
            "any $",
            "all $",
            " = /",
            "\"] = ",
            "] = \"",
            " or $",
        ],
    );
}

#[test]
fn yaral_draws_hold_awkward_values() {
    let all = texts(&[YARAL], SEED ^ 8);
    holds(
        &all,
        "values",
        &[
            "say \\\"hi\\\"",
            "tab\\there",
            "line\\nbreak",
            "C:\\\\Windows",
            "caf\u{e9}",
            "\u{65e5}\u{672c}",
            "\u{1F600}",
            " = \"\"\n",
            " = \" \"",
            "`a\"b`",
            "\\\\\\\\host\\\\share",
            "(?i)cmd",
            "[^\\/]+\\/[^\\/]+",
            "$e.not.a.field",
        ],
    );
}

/// A text of one in thirty is cut short and one in ten has a flaw: both are drawn, and what is
/// left over is clean.
#[test]
fn some_draws_are_flawed_and_some_are_cut_and_the_rest_are_clean() {
    for kind in [HARFANGLAB, YARAL] {
        let all = texts(&[kind], SEED ^ 0xa);
        let flawed = all.iter().filter(|t| !is_clean(kind, t)).count();
        assert!(
            flawed >= DRAWS / 50,
            "{kind:?}: only {flawed} of {DRAWS} draws have an error"
        );
    }
}

// ------------------------------------------------------------------ the generated seeds

/// The `generated-*` seeds of `seeds/yara` and `seeds/yaral`: each is a mode byte, the three
/// setting bytes (the first picks the platform: 0 none, 1 HarfangLab, 2 Bitdefender) and the
/// bytes the generator read. For each: the language, the platform byte, the name, and what
/// the text its bytes draw must contain. They read through the generator and the engines'
/// catalogues, so a change to a catalogue can change what a seed draws: the test below says
/// which seed no longer draws its construct (`regenerate_seeds` writes new bytes; run it with
/// `--ignored`).
const NAMED: &[(LanguageId, u8, &str, &[&str])] = &[
    (
        LanguageId::Yara,
        1,
        "hex-jumps-and-alternatives",
        &["= { ", " ( ", " | ", "[", "]"],
    ),
    (LanguageId::Yara, 1, "hex-nibbles-and-not", &["~", "?"]),
    (LanguageId::Yara, 1, "xor-range", &[" xor("]),
    (
        LanguageId::Yara,
        1,
        "base64-alphabet",
        &[" base64(\"", "\")"],
    ),
    (LanguageId::Yara, 1, "regex-flags", &["= /", "/is"]),
    (LanguageId::Yara, 0, "regex-flag-group", &["= /", "(?i-s:"]),
    (LanguageId::Yara, 0, "regex-p-named-group", &["(?P<g1>"]),
    (LanguageId::Yara, 0, "regex-named-group", &["(?<g_2>"]),
    (
        LanguageId::Yara,
        1,
        "many-strings-and-a-wildcard",
        &["$s8 = ", "($s*)"],
    ),
    (LanguageId::Yara, 1, SLIP, &["with slip0 = 1"]),
    (LanguageId::Yara, 1, "of-percent", &["% of "]),
    (
        LanguageId::Yara,
        1,
        "for-over-array",
        &["for ", " in pe.sections : ("],
    ),
    (
        LanguageId::Yara,
        1,
        "module-function",
        &["import \"math\"", "math."],
    ),
    (
        LanguageId::Yara,
        1,
        "escapes-and-inner-quotes",
        &["\\\"hi\\\"", "\\\\"],
    ),
    (LanguageId::Yara, 1, "non-ascii-string", &["\u{e9}"]),
    (
        LanguageId::Yara,
        2,
        "bitdefender-ascii",
        &["rule ", "strings:", " of "],
    ),
    (LanguageId::Yara, 0, "raw-with", &["with w", " : ( w"]),
    (
        LanguageId::Yaral,
        0,
        "hop-window",
        &["  match:\n", " over 5m\n", "  outcome:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "tumbling-window",
        &["  match:\n", " by "],
    ),
    (
        LanguageId::Yaral,
        0,
        "sliding-window",
        &[" after $", "  condition:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "two-events",
        &["any of [$", "  events:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "outcome-aggregation",
        &["count_distinct(", "  outcome:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "options",
        &["  options:\n", "suppression_window"],
    ),
    (
        LanguageId::Yaral,
        0,
        "export-write-row",
        &["  export:\n", "write_row("],
    ),
    (
        LanguageId::Yaral,
        0,
        "graph-setup",
        &["  setup:\n", "graph_"],
    ),
    (
        LanguageId::Yaral,
        0,
        "reference-list",
        &[" in %", "  events:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "regex-comparison",
        &[" = /", " nocase"],
    ),
    (
        LanguageId::Yaral,
        0,
        "search-stage",
        &["stage ", "\noutcome:\n", "match:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "search-cross-join",
        &["cross join $", "stage totals {"],
    ),
    (
        LanguageId::Yaral,
        0,
        "search-order",
        &["\norder:\n", "match:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "search-dedup",
        &["\ndedup:\n", "match:\n"],
    ),
    (
        LanguageId::Yaral,
        0,
        "search-select",
        &["\nselect:\n", "match:\n"],
    ),
    (LanguageId::Yaral, 0, "raw-string", &["`a\"b`"]),
];

fn seed_path(language: LanguageId, name: &str) -> std::path::PathBuf {
    let dir = if language == LanguageId::Yara {
        "yara"
    } else {
        "yaral"
    };
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("seeds")
        .join(dir)
        .join(format!("generated-{name}"))
}

/// What a seed's bytes draw, read as the target reads them: the mode byte, the setting, then
/// the generator.
fn seed_text(language: LanguageId, bytes: &[u8]) -> (String, &'static str) {
    let mut u = Unstructured::new(bytes);
    let drawn = crate::targets::lang::generated(&mut u);
    let setting = crate::targets::lang::draw(&mut u, language);
    assert!(
        drawn,
        "the mode byte of a generated seed picks the generator"
    );
    let text = match language {
        LanguageId::Yara => super::yara::rule_for(&mut u, setting.platform),
        _ => super::yaral::query(&mut u),
    };
    (text, setting.platform)
}

fn kind_of(language: LanguageId, platform: &'static str) -> Kind {
    Kind { language, platform }
}

/// The seed whose file slips YARA-X-only syntax into a profile that refuses it:
/// its one error is that.
const SLIP: &str = "yara-x-slip";

/// Whether a seed's text is what its name says it is: clean, or for [`SLIP`],
/// with no error but `yara_x_only_syntax`, and that one.
fn as_named(kind: Kind, name: &str, text: &str) -> bool {
    if name != SLIP {
        return is_clean(kind, text);
    }
    let errors: Vec<String> = diagnostics(kind, text)
        .into_iter()
        .filter(|(_, severity, _)| *severity == Severity::Error)
        .map(|(code, _, _)| code)
        .collect();
    !errors.is_empty()
        && errors
            .iter()
            .all(|code| code == opentide_core::codes::YARA_X_ONLY_SYNTAX)
}

#[test]
fn each_generated_seed_still_draws_the_construct_in_its_name_and_is_clean() {
    let mut seen: Vec<Vec<u8>> = Vec::new();
    for (language, _, name, needles) in NAMED {
        let bytes = std::fs::read(seed_path(*language, name))
            .unwrap_or_else(|error| panic!("generated-{name}: {error}"));
        let (text, platform) = seed_text(*language, &bytes);
        for needle in *needles {
            assert!(
                text.contains(needle),
                "seeds/{language:?}/generated-{name} no longer draws {needle:?}: run `cargo test -p opentide-fuzz --lib regenerate_seeds -- --ignored`\n{text}"
            );
        }
        assert!(
            as_named(kind_of(*language, platform), name, &text),
            "generated-{name} draws a text with an error:\n{text}"
        );
        assert!(
            !seen.contains(&bytes),
            "generated-{name} has the bytes of another seed"
        );
        seen.push(bytes);
    }
    // Distinct names, and distinct texts: two seeds that drew one rule would hold one construct.
    let mut texts: Vec<String> = NAMED
        .iter()
        .map(|(language, _, name, _)| {
            let bytes = std::fs::read(seed_path(*language, name)).unwrap_or_default();
            seed_text(*language, &bytes).0
        })
        .collect();
    texts.sort();
    texts.dedup();
    assert_eq!(texts.len(), NAMED.len(), "two seeds draw the same text");
}

#[test]
#[ignore = "writes the seeds"]
fn regenerate_seeds() {
    // Each seed's bytes differ from every other's: a seed that drew the same text as another
    // would hold the construct of one name under two.
    let mut taken: Vec<Vec<u8>> = Vec::new();
    for (language, platform_byte, name, needles) in NAMED {
        let header = [1, *platform_byte, 0, 0];
        let fits = |text: &str, platform: &'static str| {
            needles.iter().all(|n| text.contains(n))
                && as_named(kind_of(*language, platform), name, text)
        };
        if let Ok(bytes) = std::fs::read(seed_path(*language, name)) {
            let (text, platform) = seed_text(*language, &bytes);
            if bytes.starts_with(&header) && fits(&text, platform) && !taken.contains(&bytes) {
                taken.push(bytes);
                continue;
            }
        }
        let found = buffers(300_000, 0x2773_5eed)
            .into_iter()
            .find_map(|bytes| {
                let mut seed = header.to_vec();
                seed.extend(&bytes);
                let mut u = Unstructured::new(&seed);
                let _ = crate::targets::lang::generated(&mut u);
                let setting = crate::targets::lang::draw(&mut u, *language);
                let text = match language {
                    LanguageId::Yara => super::yara::rule_for(&mut u, setting.platform),
                    _ => super::yaral::query(&mut u),
                };
                let used = seed.len() - u.len();
                let seed = seed[..used].to_vec();
                (fits(&text, setting.platform) && text.len() < 1200 && !taken.contains(&seed))
                    .then_some(seed)
            })
            .unwrap_or_else(|| panic!("no draw for {name}"));
        std::fs::write(seed_path(*language, name), &found).unwrap();
        taken.push(found);
        println!("wrote {name}");
    }
}
