//! The tests of the ES|QL and EQL generators (#2770): over 10,000 fixed-seed
//! draws each, at least four in five parse, every node kind of each grammar is
//! drawn, the draws hold the awkward values, the stack the setting draws gates
//! the commands and functions, and each `generated-*` seed is distinct and holds
//! the construct it is named for. (The KQL and SPL tests are `mod.rs`'s.)

use arbitrary::Unstructured;
use opentide_analysis::{LanguageId, engines};

use crate::targets::lang::{STACKS, draw, generated as is_generated};

/// How many draws a test makes.
const DRAWS: usize = 10_000;

/// The seed of the draws: fixed, so that the rate is the same on every run.
const SEED: u64 = 0x2770_0000_0001;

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

const LANGUAGES: [LanguageId; 2] = [LanguageId::Esql, LanguageId::Eql];

/// The query `bytes` draw on `stack` (ES|QL's setting; EQL has none).
fn generated_on(language: LanguageId, bytes: &[u8], stack: Option<&'static str>) -> String {
    let mut u = Unstructured::new(bytes);
    match language {
        LanguageId::Esql => super::esql::query(&mut u, stack),
        _ => super::eql::query(&mut u),
    }
}

/// The query `bytes` draw on no stack.
fn generated(language: LanguageId, bytes: &[u8]) -> String {
    generated_on(language, bytes, None)
}

/// The stack of the `index`th draw: the stacks a target draws, in turn.
fn stack_of(index: usize) -> Option<&'static str> {
    STACKS.get(index % STACKS.len()).copied().flatten()
}

/// Whether `text` has a syntax error as an engine reads it by default.
fn has_syntax_error(language: LanguageId, text: &str) -> bool {
    engines::engine(language)
        .map(|engine| engine.analyze(text))
        .is_some_and(|found| {
            found
                .diagnostics
                .iter()
                .any(|d| d.code.ends_with("_parse_error"))
        })
}

/// The draws that parse, in tenths of a percent, the rate of each stack, and the
/// first draws that do not.
fn validity(language: LanguageId) -> (usize, Vec<usize>, Vec<String>) {
    let mut valid = 0usize;
    let mut by_stack = vec![(0usize, 0usize); STACKS.len()];
    let mut invalid = Vec::new();
    for (index, bytes) in buffers(DRAWS, SEED).iter().enumerate() {
        let text = generated_on(language, bytes, stack_of(index));
        let slot = &mut by_stack[index % STACKS.len()];
        slot.1 += 1;
        if has_syntax_error(language, &text) {
            if invalid.len() < 8 {
                invalid.push(text);
            }
        } else {
            valid += 1;
            slot.0 += 1;
        }
    }
    let rates = by_stack.iter().map(|(v, n)| v * 1000 / n.max(&1)).collect();
    (valid * 1000 / DRAWS, rates, invalid)
}

fn at_least_four_in_five(language: LanguageId) {
    let (rate, by_stack, invalid) = validity(language);
    eprintln!(
        "{language:?}: {}.{}% of {DRAWS} draws parse (by stack {by_stack:?} in tenths of a percent)",
        rate / 10,
        rate % 10
    );
    assert!(
        rate >= 800,
        "{}.{}% of {DRAWS} {language:?} draws parse; some that do not:\n{}",
        rate / 10,
        rate % 10,
        invalid.join("\n---\n")
    );
    assert!(
        by_stack.iter().all(|r| *r >= 800),
        "{language:?}: a stack's draws parse less than 80%: {by_stack:?}"
    );
}

#[test]
fn at_least_four_esql_queries_in_five_parse() {
    at_least_four_in_five(LanguageId::Esql);
}

#[test]
fn at_least_four_eql_queries_in_five_parse() {
    at_least_four_in_five(LanguageId::Eql);
}

#[test]
fn a_query_is_a_function_of_its_bytes() {
    for language in LANGUAGES {
        for (index, bytes) in buffers(50, SEED ^ 1).iter().enumerate() {
            let stack = stack_of(index);
            assert_eq!(
                generated_on(language, bytes, stack),
                generated_on(language, bytes, stack)
            );
        }
    }
}

#[test]
fn no_bytes_is_a_short_plain_query() {
    for language in LANGUAGES {
        let text = generated(language, &[]);
        assert!(
            !text.is_empty() && text.len() < 200,
            "{language:?}: {text:?}"
        );
        assert!(!has_syntax_error(language, &text), "{language:?}: {text:?}");
    }
}

/// The draws of `buffers`, on the stacks in turn.
fn texts(language: LanguageId, seed: u64) -> Vec<String> {
    buffers(DRAWS, seed)
        .iter()
        .enumerate()
        .map(|(index, bytes)| generated_on(language, bytes, stack_of(index)))
        .collect()
}

/// What the draws cover: every construct named, drawn at least once (cased as
/// the query's style says), and the draws mostly different.
fn covers(language: LanguageId, needles: &[&str]) {
    let texts: Vec<String> = texts(language, SEED ^ 2)
        .iter()
        .map(|text| text.to_lowercase())
        .collect();
    for needle in needles {
        assert!(
            texts.iter().any(|text| text.contains(needle)),
            "{language:?}: no draw of {DRAWS} has `{needle}`"
        );
    }
    let mut distinct = texts.clone();
    distinct.sort();
    distinct.dedup();
    assert!(
        distinct.len() * 10 > DRAWS * 9,
        "{language:?}: only {} of {DRAWS} draws are different",
        distinct.len()
    );
}

#[test]
fn esql_draws_cover_every_command_and_the_expression_forms() {
    covers(
        LanguageId::Esql,
        &[
            "from ",
            "| where ",
            "| eval ",
            "| keep ",
            "| drop ",
            "| rename ",
            "| sort ",
            "| limit ",
            "| stats ",
            " by ",
            "| inline stats ",
            "| inlinestats ",
            "| dissect ",
            "| grok ",
            "| enrich ",
            "| mv_expand ",
            "| lookup join ",
            "| left join ",
            "| change_point ",
            "| completion ",
            "| sample ",
            "| fork ",
            "| rerank ",
            "| fuse",
            "| uri_parts ",
            "| user_agent ",
            "| ip_location ",
            "| dedup",
            "| mmr ",
            "| highlight",
            "| fillnull ",
            "metadata ",
            " is null",
            " is not null",
            " like ",
            " rlike ",
            " in (",
            " not in (",
            "::",
            "count(*)",
            "bucket(",
            "row ",
            "show info",
            "explain (",
            "set ",
            "promql ",
            "ts ",
        ],
    );
}

#[test]
fn eql_draws_cover_queries_pipes_and_conditions() {
    covers(
        LanguageId::Eql,
        &[
            " where ",
            "any where",
            "sequence",
            "with maxspan=",
            "with runs=",
            "until ",
            "sample",
            "join",
            "![",
            "| head ",
            "| tail ",
            " and ",
            " or ",
            "not ",
            " in (",
            " in~ (",
            " like ",
            " like~ ",
            " regex ",
            " regex~ ",
            " : ",
            " of [",
            "cidrmatch(",
            "length(",
            "~(",
            "[0]",
        ],
    );
}

/// A node kind's name as the grammars spell it, comparable: `NotList`,
/// `not_list` and `notlist` are one.
fn normal(kind: &str) -> String {
    kind.chars()
        .filter(|c| *c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// Productions a generator does not write on purpose, each with its reason:
/// none. (`NAMED_PARAMETERS` and `JOIN_QUALIFIER` are not in the ES|QL listing
/// the engine gives, `opentide_esql::production_names`, which leaves them out
/// itself; every other production of both grammars is drawn.)
const LEFT_OUT: &[&str] = &[];

/// The kinds of a text's tree.
type KindsOf = fn(&str) -> Vec<String>;

/// The node kinds each grammar declares, and the kinds of a text's tree.
fn grammar(language: LanguageId) -> (Vec<String>, KindsOf) {
    match language {
        LanguageId::Esql => (
            opentide_esql::production_names()
                .into_iter()
                .map(str::to_owned)
                .collect(),
            |text| {
                opentide_esql::debug_kinds(text)
                    .1
                    .into_iter()
                    .map(str::to_owned)
                    .collect()
            },
        ),
        _ => (opentide_eql::debug_node_kinds(), |text| {
            opentide_eql::debug_kinds(text).1
        }),
    }
}

/// Every production of each grammar is drawn at least once in 10,000 draws, so a
/// generator that stops reaching one (a catalog that changed, a branch that was
/// lost, a production added to the grammar) is found here and not by a fuzzing run
/// that never gets there.
#[test]
fn every_node_kind_of_each_grammar_is_drawn() {
    for language in LANGUAGES {
        let (all, kinds) = grammar(language);
        assert!(all.len() > 30, "{language:?}: {} productions", all.len());
        let mut drawn = std::collections::BTreeSet::new();
        for text in texts(language, SEED ^ 4) {
            for kind in kinds(&text) {
                drawn.insert(normal(&kind));
            }
        }
        let missing: Vec<&String> = all
            .iter()
            .filter(|kind| {
                let kind = normal(kind);
                !drawn.contains(&kind) && !LEFT_OUT.contains(&kind.as_str())
            })
            .collect();
        assert!(
            missing.is_empty(),
            "{language:?}: no draw of {DRAWS} reaches {missing:?}"
        );
    }
}

/// The awkward values a query holds: an escape, an inner quote, an empty string,
/// a character outside ASCII (two bytes, and four), a path with backslashes,
/// a raw string with quotes inside.
#[test]
fn the_draws_hold_escapes_inner_quotes_empty_strings_and_non_ascii_values() {
    for (language, needles) in [
        (
            LanguageId::Esql,
            &[
                "\\\"",
                "\"\"",
                "\u{e9}",
                "\u{1F600}",
                "\\\\",
                "\\n",
                "\"\"\"",
                "`",
            ][..],
        ),
        (
            LanguageId::Eql,
            &[
                "\\\"",
                "\"\"",
                "\u{e9}",
                "\u{1F600}",
                "\\\\",
                "\\n",
                "\"\"\"",
                "`",
            ][..],
        ),
    ] {
        let texts = texts(language, SEED ^ 5);
        for needle in needles {
            assert!(
                texts.iter().any(|text| text.contains(needle)),
                "{language:?}: no draw of {DRAWS} has {needle:?}"
            );
        }
    }
}

/// The commands the catalog says a stack lacks, as the catalog says it.
fn commands_lacking(stack: &str) -> Vec<String> {
    let target = opentide_esql::StackTarget::parse(stack);
    opentide_esql::Catalog::cached()
        .commands
        .iter()
        .filter(|c| c.alias_of.is_none() && !c.name.contains(' '))
        .filter(|c| {
            c.availability()
                .is_some_and(|a| !target.is_some_and(|t| a.on(t)))
        })
        .map(|c| c.name.clone())
        .collect()
}

/// The functions the catalog says a stack lacks.
fn functions_lacking(stack: &str) -> Vec<String> {
    let target = opentide_esql::StackTarget::parse(stack);
    let catalog = opentide_esql::Catalog::cached();
    let accepted: std::collections::BTreeSet<&str> = catalog
        .functions
        .iter()
        .filter(|f| {
            f.availability()
                .is_none_or(|a| target.is_some_and(|t| a.on(t)))
        })
        .flat_map(|f| std::iter::once(f.name.as_str()).chain(f.aliases.iter().map(String::as_str)))
        .collect();
    catalog
        .functions
        .iter()
        .filter(|f| !accepted.contains(f.name.as_str()))
        .map(|f| f.name.clone())
        .collect()
}

/// `text` without its strings: the query in a `KQL` or a `QSTR` has a `|` and a `(` of
/// its own. In a text that does not parse, where a string ends is not known: what is
/// before its first such call.
fn outside_strings(text: &str) -> String {
    if opentide_esql::analyze(text)
        .diagnostics
        .iter()
        .any(|d| d.code == opentide_core::codes::ESQL_PARSE_ERROR)
    {
        let lower = text.to_ascii_lowercase();
        let end = ["kql(", "qstr("].iter().filter_map(|c| lower.find(c)).min();
        return text
            .get(..end.unwrap_or(text.len()))
            .unwrap_or(text)
            .to_owned();
    }
    opentide_esql::syntax_tree(text)
        .descendants_with_tokens()
        .filter_map(|element| element.into_token())
        .filter(|token| !token.text().starts_with('"'))
        .map(|token| token.text().to_owned())
        .collect()
}

/// The words of `text` that are followed by `(`, lower-cased.
fn called(text: &str) -> Vec<String> {
    let lower = text.to_lowercase();
    let mut out = Vec::new();
    let mut word = String::new();
    for c in lower.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        if c == '(' && !word.is_empty() {
            out.push(std::mem::take(&mut word));
        }
        word.clear();
    }
    out
}

/// The words of `text` that follow a `|`, lower-cased.
fn commands_of(text: &str) -> Vec<String> {
    text.to_lowercase()
        .split('|')
        .skip(1)
        .filter_map(|part| {
            part.split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .find(|w| !w.is_empty())
                .map(str::to_owned)
        })
        .collect()
}

/// The stack a setting draws is what a query writes: on `8.19` and on `9.1`, the
/// commands and the functions the catalog gives the line and no other; with no
/// stack, and with one that does not parse (`"nine"`), a name some line lacks
/// is written too.
#[test]
fn the_stack_of_the_setting_picks_the_commands_and_functions() {
    let buffers = buffers(DRAWS, SEED ^ 6);
    for stack in ["8.19", "9.1", "9.5"] {
        let (commands, functions) = (commands_lacking(stack), functions_lacking(stack));
        assert!(
            !commands.is_empty() && !functions.is_empty(),
            "{stack}: the catalog has names the line lacks"
        );
        for bytes in &buffers {
            let text = outside_strings(&generated_on(LanguageId::Esql, bytes, Some(stack)));
            if let Some(found) = commands_of(&text).iter().find(|c| commands.contains(c)) {
                panic!("on {stack} a draw writes the command `{found}`:\n{text}");
            }
            if let Some(found) = called(&text).iter().find(|f| functions.contains(f)) {
                panic!("on {stack} a draw writes the function `{found}`:\n{text}");
            }
        }
    }
    for stack in [None, Some("nine")] {
        let (commands, functions) = (commands_lacking("8.19"), functions_lacking("8.19"));
        let (mut with_command, mut with_function) = (false, false);
        for bytes in &buffers {
            let text = outside_strings(&generated_on(LanguageId::Esql, bytes, stack));
            with_command |= commands_of(&text).iter().any(|c| commands.contains(c));
            with_function |= called(&text).iter().any(|f| functions.contains(f));
        }
        assert!(
            with_command && with_function,
            "{stack:?}: no draw has a command ({with_command}) and a function ({with_function}) that 8.19 lacks"
        );
    }
}

/// The `generated-*` seeds of `seeds/esql` and `seeds/eql`: each name, the stack
/// byte of the setting it is drawn on (ES|QL's; the index into `STACKS`), and
/// what the query its bytes draw must contain (lower-cased: a query's keywords
/// are cased by its style). The bytes read through the generator and the engines'
/// catalogs, so a change to a catalog can change what a seed draws: this test
/// says which seed no longer draws its construct (`regenerate_seeds` writes new
/// bytes; run it with `--ignored`).
const NAMED: &[(LanguageId, &str, u8, &[&str])] = &[
    (LanguageId::Esql, "stats-by", 0, &["| stats ", " by "]),
    (LanguageId::Esql, "eval-cast", 0, &["| eval ", "::"]),
    (
        LanguageId::Esql,
        "lookup-join",
        0,
        &["| lookup join ", " on "],
    ),
    (LanguageId::Esql, "fork-branches", 3, &["| fork (", ") ("]),
    (LanguageId::Esql, "inline-stats", 3, &["| inline stats "]),
    (LanguageId::Esql, "from-subquery", 0, &["from (from "]),
    (LanguageId::Esql, "enrich-with", 0, &["| enrich ", " with "]),
    (
        LanguageId::Esql,
        "dissect-option",
        0,
        &["| dissect ", "append_separator="],
    ),
    (
        LanguageId::Esql,
        "completion-map",
        3,
        &["| completion ", "{ \""],
    ),
    (LanguageId::Esql, "explain", 0, &["explain ("]),
    (LanguageId::Esql, "unknown-command", 0, &["| no_such_"]),
    // The query in a string (#4475), by what its engine alone tells apart.
    (LanguageId::Esql, "kql-field", 0, &["kql(\"", ":"]),
    (LanguageId::Esql, "kql-raw", 0, &["kql(\"\"\"", ":"]),
    (LanguageId::Esql, "kql-escaped", 0, &["kql(\"", ": \\\""]),
    (LanguageId::Esql, "kql-nested", 0, &["kql(\"", ":{"]),
    (
        LanguageId::Esql,
        "kql-option",
        0,
        &["kql(\"", "\"default_field\""],
    ),
    (LanguageId::Esql, "qstr-field", 0, &["qstr(\"", ":"]),
    (LanguageId::Esql, "qstr-range", 0, &["qstr(\"", " to "]),
    (LanguageId::Esql, "serverless-dedup", 4, &["| dedup"]),
    (LanguageId::Esql, "metadata-fields", 0, &[" metadata "]),
    (LanguageId::Esql, "promql-call", 3, &["promql ", "(", ")"]),
    (
        LanguageId::Eql,
        "sequence-maxspan",
        0,
        &["sequence ", "with maxspan="],
    ),
    (
        LanguageId::Eql,
        "sequence-until",
        0,
        &["sequence", "until ["],
    ),
    (LanguageId::Eql, "sample-by", 0, &["sample by "]),
    (LanguageId::Eql, "join-terms", 0, &["join\n  [", "] by "]),
    (LanguageId::Eql, "missing-event", 0, &["![ "]),
    (LanguageId::Eql, "pipe-head", 0, &["| head "]),
    (LanguageId::Eql, "regex-predicate", 0, &[" regex "]),
    (LanguageId::Eql, "like-insensitive", 0, &[" like~ ("]),
    (LanguageId::Eql, "lineage", 0, &["descendant of [ "]),
    (LanguageId::Eql, "function-call", 0, &["cidrmatch("]),
    (LanguageId::Eql, "run-count", 0, &["with runs="]),
];

fn seed_path(language: LanguageId, name: &str) -> std::path::PathBuf {
    let dir = if language == LanguageId::Esql {
        "esql"
    } else {
        "eql"
    };
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("seeds")
        .join(dir)
        .join(format!("generated-{name}"))
}

/// The query a target draws from a seed's bytes, as the target reads them: the
/// mode byte, the setting, then the query.
fn drawn_by_target(language: LanguageId, bytes: &[u8]) -> Option<String> {
    let mut u = Unstructured::new(bytes);
    if !is_generated(&mut u) {
        return None;
    }
    let setting = draw(&mut u, language);
    Some(match language {
        LanguageId::Esql => super::esql::query(&mut u, setting.stack),
        _ => super::eql::query(&mut u),
    })
}

fn draws(language: LanguageId, name: &str, needles: &[&str]) -> bool {
    let bytes = std::fs::read(seed_path(language, name))
        .unwrap_or_else(|error| panic!("generated-{name}: {error}"));
    drawn_by_target(language, &bytes).is_some_and(|text| {
        let text = text.to_lowercase();
        needles.iter().all(|n| text.contains(n))
    })
}

#[test]
fn each_generated_seed_still_draws_the_construct_in_its_name() {
    for (language, name, _, needles) in NAMED {
        assert!(
            draws(*language, name, needles),
            "seeds/{language:?}/generated-{name} no longer draws {needles:?}: run `cargo test -p opentide-fuzz --lib regenerate_seeds -- --ignored`"
        );
    }
}

/// The seeds are different from each other: in their bytes and in the queries
/// they draw; every `generated-*` file is named in `NAMED` and each name has a file.
#[test]
fn the_generated_seeds_are_distinct_and_all_named() {
    for language in LANGUAGES {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("seeds")
            .join(if language == LanguageId::Esql {
                "esql"
            } else {
                "eql"
            });
        let mut on_disk: Vec<String> = std::fs::read_dir(&dir)
            .unwrap_or_else(|error| panic!("{}: {error}", dir.display()))
            .filter_map(Result::ok)
            .map(|entry| entry.file_name().to_string_lossy().into_owned())
            .filter(|name| name.starts_with("generated-"))
            .collect();
        on_disk.sort();
        let mut named: Vec<String> = NAMED
            .iter()
            .filter(|(l, ..)| *l == language)
            .map(|(_, name, ..)| format!("generated-{name}"))
            .collect();
        named.sort();
        assert_eq!(on_disk, named, "{language:?}: seeds on disk and in NAMED");
        let mut bytes = Vec::new();
        let mut queries = Vec::new();
        for (_, name, ..) in NAMED.iter().filter(|(l, ..)| *l == language) {
            let seed = std::fs::read(seed_path(language, name))
                .unwrap_or_else(|error| panic!("generated-{name}: {error}"));
            queries.push((
                name,
                drawn_by_target(language, &seed)
                    .unwrap_or_else(|| panic!("generated-{name} is not a generated input")),
            ));
            bytes.push((name, seed));
        }
        for (i, (a, abytes)) in bytes.iter().enumerate() {
            for (b, bbytes) in &bytes[i + 1..] {
                assert_ne!(
                    abytes, bbytes,
                    "generated-{a} and generated-{b} are the same bytes"
                );
            }
            for (b, bquery) in &queries[i + 1..] {
                assert_ne!(
                    &queries[i].1, bquery,
                    "generated-{a} and generated-{b} draw the same query"
                );
            }
        }
        for (name, query) in &queries {
            assert!(
                !has_syntax_error(language, query),
                "generated-{name} draws a query that does not parse:\n{query}"
            );
        }
    }
}

/// A seed is the mode byte (generated), the three setting bytes (the platform,
/// the profile, the stack), and the bytes the generator read.
#[test]
#[ignore = "writes the seeds"]
fn regenerate_seeds() {
    for (language, name, stack, needles) in NAMED {
        if std::fs::metadata(seed_path(*language, name)).is_ok() && draws(*language, name, needles)
        {
            continue;
        }
        let platform = u8::from(*language == LanguageId::Esql || *language == LanguageId::Eql);
        // The bytes the other seeds of the language have: a seed draws its own query.
        let taken: Vec<Vec<u8>> = NAMED
            .iter()
            .filter(|(l, n, ..)| l == language && n != name)
            .filter_map(|(l, n, ..)| std::fs::read(seed_path(*l, n)).ok())
            .collect();
        let found = buffers(200_000, 0x2770_5eed)
            .into_iter()
            .find_map(|bytes| {
                let mut u = Unstructured::new(&bytes);
                let text = match language {
                    LanguageId::Esql => super::esql::query(&mut u, stack_of(usize::from(*stack))),
                    _ => super::eql::query(&mut u),
                };
                let used = bytes.len() - u.len();
                let lower = text.to_lowercase();
                let fits = needles.iter().all(|n| lower.contains(n))
                    && text.len() < 420
                    && !has_syntax_error(*language, &text);
                let mut seed = vec![1, platform, 0, *stack];
                seed.extend_from_slice(&bytes[..used]);
                (fits && !taken.contains(&seed)).then_some(seed)
            })
            .unwrap_or_else(|| panic!("no draw for {name}"));
        let seed = found;
        std::fs::write(seed_path(*language, name), seed).unwrap();
        println!("wrote {name}");
    }
}
