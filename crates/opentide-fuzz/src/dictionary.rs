//! The dictionary of a language target (#2762): the tokens the engine's `TokenInsert` and
//! `TokenReplace` mutations put into an input.
//!
//! A byte-level mutation rarely writes `summarize` or `mv-expand` by chance, and a query with one
//! of them is what reaches the code behind it. The tokens are read from the engines' compiled-in
//! tables, so that a language that gains a keyword gains the token with it: the keywords and
//! punctuation of its highlight table (`crates/opentide-highlight/src/keywords/<lang>.rs`, the
//! words its lexer is held to) and the function names of its catalog
//! (`data/catalogs/<lang>/functions.toml`), for the languages that have one.
//!
//! What the tables leave out is a short list here: the boolean words and comparison words some
//! languages' lexers know that no highlight capture of their own names.
//!
//! The language targets have one: a target named for a query language
//! (`opentide_core::LanguageId::QUERY_LANGUAGES`). The Tide file targets (`semantic`, `tide`,
//! `from_node`) have a short one of their own, [`TIDE_TOKENS`] and [`ALIAS_TOKENS`] (#2992, #2993). Every other target's is
//! empty.

use std::collections::BTreeSet;

use opentide_core::LanguageId;

use crate::targets::lower;

/// The query language a target of this name fuzzes, when it is one.
pub fn language(target: &str) -> Option<LanguageId> {
    LanguageId::QUERY_LANGUAGES
        .iter()
        .copied()
        .find(|language| language.as_str() == target)
}

/// Words a language knows that its highlight table does not list: the boolean operators of the
/// languages whose lexer reads them as words (`tm_extras` colours them from its own pattern),
/// comparison words and the literals a query is made of.
#[expect(
    clippy::too_many_lines,
    reason = "one match arm per language: the table grows with each"
)]
fn extra(language: LanguageId) -> &'static [&'static str] {
    match language {
        LanguageId::Spl => &[
            "AND",
            "OR",
            "NOT",
            "and",
            "or",
            "not",
            "index=",
            "earliest=",
            "latest=",
        ],
        LanguageId::Esql => &[
            "and",
            "or",
            "not",
            "like",
            "rlike",
            "in",
            "is null",
            "is not null",
            // A query in a string, its quotes, and an option.
            "KQL(\"",
            "QSTR(\"",
            "\"\"\"",
            "\\\"",
            "{\"default_field\": \"*\"}",
        ],
        LanguageId::Eql => &[
            "like", "regex", "in~", "like~", "regex~", "true", "false", "null",
        ],
        LanguageId::Kuery => &["and", "or", "not", "AND", "OR", "NOT"],
        LanguageId::Lucene => &["AND", "OR", "NOT", "&&", "||", "!", "+", "-"],
        LanguageId::Falco => &[
            "contains",
            "icontains",
            "startswith",
            "endswith",
            "in",
            "pmatch",
            "exists",
            "glob",
            "bcontains",
            "iglob",
            "intersects",
        ],
        LanguageId::Cql => &["and", "or", "not", "in"],
        LanguageId::Datadog => &["AND", "OR", "NOT", "-"],
        LanguageId::S1ql => &[
            "and",
            "or",
            "not",
            "in",
            "contains",
            "matches",
            "starts_with",
            "ends_with",
            "contains:anycase",
            "any(",
            "lower(",
            "$\"",
            "!=",
            "[*]",
            // A hunt's stages.
            "| filter ",
            "| columns ",
            "| let x = ",
            "| group count() by ",
            "| sort -",
            "| limit 1",
            "| nolimit",
            "| parse '$x$' from ",
            "| lookup x from t by ",
            "| union (",
            "| left join (",
            "| transpose ",
            "| compare ",
            "| top 5 ",
            "in (a = 1 | columns ",
            " on ",
            "func(x) -> ",
            // OCSF attributes with an enum, and values they take and do not.
            "severity_id = ",
            "class_uid = ",
            "type_uid = ",
            "activity_id = 'Create'",
            "actor.user.type_id = ",
            "'High'",
            " = 4",
            " = 7",
            "400000",
        ],
        LanguageId::Yara => &[
            "true",
            "false",
            "filesize",
            "entrypoint",
            "uint8",
            "uint32",
            "all of them",
        ],
        LanguageId::Yaral => &["true", "false", "$e", "$e.metadata.event_type"],
        // The keys a rule, a correlation and a filter are made of, the value modifiers, and
        // the forms of a condition and of YAML that a byte mutation rarely writes.
        LanguageId::Sigma => &[
            "title:",
            "logsource:",
            "detection:",
            "condition:",
            "product:",
            "category:",
            "service:",
            "correlation:",
            "filter:",
            "timeframe:",
            "rules:",
            "group-by:",
            "selection:",
            "|contains",
            "|contains|all",
            "|startswith",
            "|endswith",
            "|re",
            "|cidr",
            "|exists",
            "|fieldref",
            "|windash",
            "|base64offset",
            "1 of ",
            "all of them",
            "---\n",
            "&a ",
            "*a",
            "<<: *a",
            // The types YAML gives a value: a date, a number no float holds, a tag.
            "2024-01-31",
            "2024-13-45",
            "T10:00:00Z",
            "1.0e+999",
            "0b_",
            "1:30",
            "!!int ",
            "!!float ",
            "!!timestamp ",
            "!!binary ",
            "!!str ",
            "!foo ",
            "! ",
        ],
        _ => &[],
    }
}

/// The targets that read a Tide object file (YAML) and have a dictionary.
pub const TIDE_TARGETS: &[&str] = &["semantic", "tide", "from_node"];

/// What a byte mutation of a YAML file rarely writes by chance (#2993): an anchor, an alias, an
/// alias and the comma that follows it in a list, for the first anchors a document names
/// (`generate::alias` names a chain's `a0`, `a1`, ...) and the merge key.
pub const ALIAS_TOKENS: &[&str] = &[
    "&a0 ",
    "&a1 ",
    "&a2 ",
    "*a0",
    "*a1",
    "*a2",
    "*a3",
    "*a0, ",
    "*a1, ",
    "*a2, ",
    "*a3, ",
    "<<: *a0\n",
];

/// What a byte mutation of a YAML rule rarely writes by chance (#2992): characters of more than
/// one byte (two, three and four: `é`, `日`, `😀`), which a model that treats a scalar's last
/// byte as its last character fails on (#1926), and the closing quotes and unit letters of the
/// durations (`1h`, `30m`) such a character is put after.
pub const TIDE_TOKENS: &[&str] = &[
    "\u{e9}",
    "\u{df}",
    "\u{65e5}",
    "\u{20ac}",
    "\u{1f600}",
    "\u{1f525}",
    "\u{200b}",
    "h",
    "m",
    "d",
    "s",
    "1h",
    "5m",
    "1d",
    "\"",
    "'",
];

/// The tokens of a language: its keywords and punctuation, its function names and what
/// `extra` adds, each once and none empty, sorted.
pub fn language_tokens(language: LanguageId) -> Vec<Vec<u8>> {
    let mut tokens: BTreeSet<&str> = BTreeSet::new();
    tokens.extend(extra(language).iter().copied());
    if let Some(table) = opentide_highlight::keywords(language) {
        tokens.extend(table.iter().map(|(token, _)| *token));
    }
    tokens.extend(opentide_highlight::function_names(language).iter().copied());
    tokens
        .into_iter()
        .filter(|token| !token.is_empty())
        .map(|token| token.as_bytes().to_vec())
        .collect()
}

/// The dictionary of the `lower` target (#5113), which reads every language
/// that has a lowering: their tokens together, and what parts its query from
/// the definitions beside it. A PowerQuery is S1QL's.
fn lower_tokens() -> Vec<Vec<u8>> {
    let mut tokens: BTreeSet<Vec<u8>> = opentide_lower::language::LANGUAGES
        .iter()
        .filter_map(|name| language(name))
        .flat_map(language_tokens)
        .collect();
    tokens.extend([&b"\0"[..], b"="].map(<[u8]>::to_vec));
    tokens.into_iter().collect()
}

/// The dictionary of the target called `target`: the tokens of its language, [`TIDE_TOKENS`] and
/// [`ALIAS_TOKENS`] for a Tide file target, none for any other.
pub fn tokens(target: &str) -> Vec<Vec<u8>> {
    if TIDE_TARGETS.contains(&target) {
        return TIDE_TOKENS
            .iter()
            .chain(ALIAS_TOKENS)
            .map(|token| token.as_bytes().to_vec())
            .collect();
    }
    if target == lower::NAME {
        return lower_tokens();
    }
    language(target).map(language_tokens).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A language and words its dictionary must hold: the keywords any query in it is made of.
    const MAIN: &[(&str, &[&str])] = &[
        (
            "kql",
            &[
                "where",
                "summarize",
                "project",
                "extend",
                "join",
                "union",
                "let",
                "and",
                "or",
                "ago",
            ],
        ),
        (
            "spl",
            &[
                "search", "stats", "eval", "where", "table", "rename", "by", "|",
            ],
        ),
        (
            "esql",
            &[
                "from", "where", "stats", "eval", "keep", "limit", "sort", "and", "or", "not",
            ],
        ),
        (
            "eql",
            &[
                "sequence", "where", "and", "or", "not", "by", "maxspan", "until",
            ],
        ),
        ("kuery", &["and", "or", "not", ":"]),
        ("lucene", &["AND", "OR", "NOT", ":", "TO"]),
        (
            "falco",
            &["and", "or", "not", "in", "contains", "startswith"],
        ),
        ("cql", &["and", "or", "not", "in", "|", "groupBy"]),
        ("datadog", &["AND", "OR", "NOT", ":", "TO"]),
        (
            "s1ql",
            &[
                "and",
                "or",
                "not",
                "in",
                "contains",
                "matches",
                "| filter ",
                "| union (",
            ],
        ),
        (
            "exabeam",
            &["AND", "OR", "NOT", "SELECT", "WHERE", "GROUP-BY"],
        ),
        (
            "yara",
            &["rule", "condition", "strings", "meta", "and", "or", "not"],
        ),
        (
            "yaral",
            &[
                "rule",
                "events",
                "match",
                "condition",
                "meta",
                "and",
                "or",
                "not",
            ],
        ),
        (
            "sigma",
            &[
                "and",
                "not",
                "of",
                "them",
                "|",
                "condition:",
                "logsource:",
                "|contains",
            ],
        ),
    ];

    #[test]
    fn every_query_language_has_a_dictionary_with_its_main_keywords() {
        assert_eq!(
            MAIN.len(),
            LanguageId::QUERY_LANGUAGES.len(),
            "a language is not listed here"
        );
        for (target, words) in MAIN {
            let dictionary = tokens(target);
            assert!(!dictionary.is_empty(), "{target} has no dictionary");
            for word in *words {
                assert!(
                    dictionary.iter().any(|token| token == word.as_bytes()),
                    "{target}'s dictionary lacks {word}: {} tokens",
                    dictionary.len()
                );
            }
        }
    }

    #[test]
    fn a_dictionary_has_each_token_once_and_none_empty() {
        for language in LanguageId::QUERY_LANGUAGES {
            let dictionary = language_tokens(*language);
            let set: BTreeSet<&Vec<u8>> = dictionary.iter().collect();
            assert_eq!(set.len(), dictionary.len(), "{language} repeats a token");
            assert!(dictionary.iter().all(|token| !token.is_empty()));
        }
    }

    #[test]
    fn the_catalogs_function_names_are_in_the_dictionary() {
        for (target, function) in [
            ("kql", "array_length"),
            ("esql", "mv_count"),
            ("cql", "groupBy"),
        ] {
            assert!(
                tokens(target)
                    .iter()
                    .any(|token| token == function.as_bytes()),
                "{target} lacks {function}"
            );
        }
    }

    #[test]
    fn other_targets_have_no_dictionary() {
        for target in ["magic", "config", "cli", "serve", "lint", "nope", ""] {
            assert!(tokens(target).is_empty(), "{target}");
        }
        assert_eq!(language("kql"), Some(LanguageId::Kql));
        assert_eq!(language("tide"), None);
    }

    /// #2992: the Tide file targets write characters of every length into a rule.
    #[test]
    fn the_tide_targets_have_multi_byte_tokens_of_every_length() {
        for target in TIDE_TARGETS {
            let dictionary = tokens(target);
            for length in 2..=4 {
                assert!(
                    dictionary.iter().any(|token| {
                        std::str::from_utf8(token)
                            .is_ok_and(|text| text.chars().count() == 1 && text.len() == length)
                    }),
                    "{target} has no character of {length} bytes"
                );
            }
        }
    }

    /// #2993: the Tide file targets write anchors and aliases into a file.
    #[test]
    fn the_tide_targets_have_alias_tokens() {
        for target in TIDE_TARGETS {
            let dictionary = tokens(target);
            for word in [&b"&a0 "[..], b"*a0", b"*a0, "] {
                assert!(dictionary.iter().any(|token| token == word), "{target}");
            }
        }
    }

    /// The words of `extra` that neither the highlight table nor the catalog of the language lists.
    fn only_in_extra(language: LanguageId) -> Vec<&'static str> {
        let mut listed: BTreeSet<&str> = BTreeSet::new();
        if let Some(table) = opentide_highlight::keywords(language) {
            listed.extend(table.iter().map(|(token, _)| *token));
        }
        listed.extend(opentide_highlight::function_names(language).iter().copied());
        extra(language)
            .iter()
            .copied()
            .filter(|word| !listed.contains(word))
            .collect()
    }

    /// The words of each language that only `extra` lists.
    const ONLY_IN_EXTRA: &[(LanguageId, &[&str])] = &[
        (LanguageId::Spl, &["index=", "earliest=", "latest="]),
        (
            LanguageId::Esql,
            &[
                "is null",
                "is not null",
                "KQL(\"",
                "QSTR(\"",
                "\"\"\"",
                "\\\"",
                "{\"default_field\": \"*\"}",
            ],
        ),
        (LanguageId::Eql, &["true", "false", "null"]),
        (
            LanguageId::S1ql,
            &[
                "contains:anycase",
                "any(",
                "lower(",
                "$\"",
                "[*]",
                "| filter ",
                "| columns ",
                "| let x = ",
                "| group count() by ",
                "| sort -",
                "| limit 1",
                "| nolimit",
                "| parse '$x$' from ",
                "| lookup x from t by ",
                "| union (",
                "| left join (",
                "| transpose ",
                "| compare ",
                "| top 5 ",
                "in (a = 1 | columns ",
                " on ",
                "func(x) -> ",
                "severity_id = ",
                "class_uid = ",
                "type_uid = ",
                "activity_id = 'Create'",
                "actor.user.type_id = ",
                "'High'",
                " = 4",
                " = 7",
                "400000",
            ],
        ),
        (
            LanguageId::Yara,
            &[
                "true",
                "false",
                "filesize",
                "entrypoint",
                "uint8",
                "uint32",
                "all of them",
            ],
        ),
        (
            LanguageId::Yaral,
            &["true", "false", "$e", "$e.metadata.event_type"],
        ),
    ];

    #[test]
    fn the_words_only_the_extras_know_are_in_the_dictionary_of_their_language() {
        for (language, words) in ONLY_IN_EXTRA {
            // The tables do not list them: only `extra` can put them in.
            assert_eq!(&only_in_extra(*language), words, "{language:?}");
            let tokens = language_tokens(*language);
            for word in *words {
                assert!(
                    tokens.iter().any(|token| token == word.as_bytes()),
                    "{language:?}: `{word}` is not in the dictionary"
                );
            }
        }
        // KQL has no extras: its highlight table lists every word its lexer reads as one.
        let kql = language_tokens(LanguageId::Kql);
        for word in [
            "and",
            "or",
            "not",
            "has",
            "contains",
            "startswith",
            "endswith",
            "in",
            "!in",
            "between",
            "=~",
            "!~",
        ] {
            assert!(
                kql.iter().any(|token| token == word.as_bytes()),
                "kql: `{word}`"
            );
        }
        // Every word `extra` adds is in, whatever the tables hold.
        for language in LanguageId::QUERY_LANGUAGES {
            let tokens = language_tokens(*language);
            for word in extra(*language) {
                assert!(
                    tokens.iter().any(|token| token == word.as_bytes()),
                    "{language:?}: `{word}` is not in the dictionary"
                );
            }
        }
    }
}
