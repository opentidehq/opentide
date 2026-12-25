//! Raw record paths (V7) and regular expressions (V8): each class with the spec's examples,
//! token coverage, and the findings of [`check_filters`].

use opentide_wiz::path::{PathKind, read_path};
use opentide_wiz::regex::{RegexKind, read_regex};
use opentide_wiz::token::{Class, Token, char_offset};
use opentide_wiz::{Json, check_filters};

const PLAIN_PATHS: &[&str] = &[
    "$",
    "$.responseElements.ConsoleLogin",
    "$['a.b']",
    r#"$["a b"]"#,
    "$.a[0]",
    "$[10].b",
    "$._x1",
    "$.é",
    r"$['a\'b']",
    r#"$["a\"b"]"#,
    r"$['\u00e9\uD83D\uDE00\/']",
    "$['a\u{7f}']",
    "$['[']",
];

const BROKEN_PATHS: &[(&str, usize)] = &[
    ("", 0),
    ("  ", 0),
    ("\t", 0),
    ("\u{a0}\u{2003}\u{3000}", 0),
    ("$.", 1),
    ("$..", 1),
    ("a.", 1),
    ("$[", 1),
    ("$.a]", 3),
    ("$[]", 1),
    ("$.a[]", 3),
    ("$['x", 1),
    (r#"$["x]"#, 1),
    ("$.a[0", 3),
    ("$[[0]", 1),
    ("$.a\n", 3),
    ("$\0.a", 1),
    ("$.a[?(@.b)]]", 11),
    ("]$[", 0),
    ("$.é]", 3),
    ("$[?(@.a)][]", 9),
];

const UNUSUAL_PATHS: &[(&str, usize)] = &[
    ("a.b", 0),
    ("$.*", 2),
    ("$..a", 1),
    ("$[?(@.a)]", 2),
    ("$.a-b", 3),
    (" $.a", 0),
    ("$.a ", 3),
    ("$.é\u{2003}", 3),
    ("$. a", 2),
    ("$[*]", 2),
    ("$[-1]", 2),
    ("$[01]", 2),
    ("$[0:2]", 2),
    ("$['a','b']", 5),
    (r"$['\x41']", 3),
    (r#"$['\"']"#, 3),
    (r"$['\uD800']", 3),
    ("$.a.length()", 10),
    ("$.1", 2),
    ("$a", 1),
    ("$['a\tb']", 4),
    ("$[?(@.n=='a]')]", 2),
    // "After a `?` inside a bracket, only the balance of brackets and quotes is read".
    ("$[?(@.a == [])]", 2),
    ("$[?(@.a\n&& @.b)]", 2),
];

const PLAIN_REGEXES: &[&str] = &[
    "(?i)abc",
    "[]a]",
    "[^]a]",
    "[]",
    "[^]",
    "[](a]b)",
    "[[:alpha:]]",
    "[[:^digit:]x]",
    "[[:a:]",
    r"\Q(\E",
    r"\Q(",
    "(?#(x)",
    "a|b",
    r"a\|*b",
    r"\*+",
    "a+?",
    "a{2}",
    r"[\]]",
    r"[\1]",
    "(?:a)",
    "(?<n>a)",
    "(?P<n>a)",
    "[(]",
    "(?-x)a",
    "(*UTF8)a",
    r"[\Q]\E]",
    "a]",
    "}",
    "é+",
];

const BROKEN_REGEXES: &[(&str, usize)] = &[
    ("(a", 0),
    ("a)", 1),
    ("[a", 0),
    (r"a\", 1),
    ("*a", 0),
    ("+a", 0),
    ("?a", 0),
    ("a|*b", 2),
    ("é(", 1),
    ("((a)", 0),
    ("a[^", 1),
    ("(?#x", 0),
    (")(", 0),
];

const UNUSUAL_REGEXES: &[(&str, usize)] = &[
    ("", 0),
    ("(?=a)", 0),
    ("a(?!b)", 1),
    ("(?<=a)b", 0),
    ("(?<!a)b", 0),
    ("(?>a)", 0),
    (r"(a)\1", 3),
    (r"\k<n>", 0),
    ("a*+", 1),
    ("a++", 1),
    ("a?+", 1),
    // Free spacing: warnings in place of errors.
    ("(?x)a # (", 8),
    ("(?ix:a) )", 8),
];

#[test]
fn a_plain_path_has_no_finding() {
    for path in PLAIN_PATHS {
        assert_eq!(read_path(path.as_bytes()).class, Class::Plain, "{path:?}");
    }
}

#[test]
fn a_broken_path_names_its_first_broken_place() {
    for &(path, at) in BROKEN_PATHS {
        let class = read_path(path.as_bytes()).class;
        let Class::Broken { at: byte } = class else {
            panic!("{path:?}: {class:?}");
        };
        assert_eq!(char_offset(path.as_bytes(), byte), at, "{path:?}");
    }
}

#[test]
fn an_unusual_path_names_its_first_unusual_place() {
    for &(path, at) in UNUSUAL_PATHS {
        let class = read_path(path.as_bytes()).class;
        let Class::Unusual { at: byte } = class else {
            panic!("{path:?}: {class:?}");
        };
        assert_eq!(char_offset(path.as_bytes(), byte), at, "{path:?}");
    }
}

#[test]
fn a_pattern_of_a_common_dialect_has_no_finding() {
    for pattern in PLAIN_REGEXES {
        let class = read_regex(pattern.as_bytes()).class;
        assert_eq!(class, Class::Plain, "{pattern:?}");
    }
}

#[test]
fn a_broken_pattern_names_its_first_broken_place() {
    for &(pattern, at) in BROKEN_REGEXES {
        let class = read_regex(pattern.as_bytes()).class;
        let Class::Broken { at: byte } = class else {
            panic!("{pattern:?}: {class:?}");
        };
        assert_eq!(char_offset(pattern.as_bytes(), byte), at, "{pattern:?}");
    }
}

#[test]
fn an_unusual_pattern_names_its_first_unusual_place() {
    for &(pattern, at) in UNUSUAL_REGEXES {
        let class = read_regex(pattern.as_bytes()).class;
        let Class::Unusual { at: byte } = class else {
            panic!("{pattern:?}: {class:?}");
        };
        assert_eq!(char_offset(pattern.as_bytes(), byte), at, "{pattern:?}");
    }
}

/// Every example, every prefix of it, and every pair of a small alphabet.
fn texts() -> Vec<String> {
    let examples = PLAIN_PATHS
        .iter()
        .chain(PLAIN_REGEXES)
        .copied()
        .chain(BROKEN_PATHS.iter().map(|c| c.0))
        .chain(UNUSUAL_PATHS.iter().map(|c| c.0))
        .chain(BROKEN_REGEXES.iter().map(|c| c.0))
        .chain(UNUSUAL_REGEXES.iter().map(|c| c.0));
    let mut texts = Vec::new();
    for text in examples {
        let chars = text.chars().count();
        texts.extend((0..chars).map(|n| text.chars().take(n).collect::<String>()));
        texts.push(text.to_owned());
    }
    let alphabet = [
        "$", ".", "[", "]", "(", ")", "'", "\"", "\\", "?", "*", "+", "|", "{", "}", "^", ":", "#",
        "x", "Q", "E", "u", "D", "8", "1", "é", " ", "\n",
    ];
    for a in alphabet {
        for b in alphabet {
            for c in alphabet {
                texts.push(format!("{a}{b}{c}"));
                texts.push(format!("$[{a}{b}{c}"));
                texts.push(format!("(?{a}{b}{c}"));
            }
        }
    }
    texts
}

fn covers<K>(text: &str, tokens: &[Token<K>]) {
    let mut end = 0;
    for token in tokens {
        assert_eq!(token.start, end, "{text:?}");
        assert!(token.start < token.end, "{text:?}");
        assert!(text.is_char_boundary(token.end), "{text:?}");
        end = token.end;
    }
    assert_eq!(end, text.len(), "{text:?}");
}

#[test]
fn tokens_cover_the_text_and_mark_the_broken_place() {
    for text in texts() {
        let path = read_path(text.as_bytes());
        covers(&text, &path.tokens);
        let regex = read_regex(text.as_bytes());
        covers(&text, &regex.tokens);
        if let Class::Broken { at } = path.class {
            let marked = path.tokens.iter().find(|t| t.kind == PathKind::Error);
            assert!(text.is_empty() || marked.is_some_and(|t| t.start <= at && at < t.end));
        }
        if let Class::Broken { at } = regex.class {
            let marked = regex.tokens.iter().find(|t| t.kind == RegexKind::Error);
            assert!(marked.is_some_and(|t| t.start <= at && at < t.end));
        }
    }
}

#[test]
fn the_captures_are_highlight_spec_captures() {
    let spec = include_str!("../../../highlights/spec.toml");
    let path = read_path(br#"$.a['b'][0][?(@.c)]] "#);
    let regex = read_regex(br"(?#c)^[^a]\d{2,}x+|.$)");
    let captures = path
        .tokens
        .iter()
        .map(|t| t.kind.capture())
        .chain(regex.tokens.iter().map(|t| t.kind.capture()));
    for capture in captures {
        assert!(spec.contains(&format!("\"{capture}\"")), "{capture}");
    }
    let kinds: Vec<_> = read_path(b"$.a[0]").tokens.iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        [
            PathKind::Root,
            PathKind::Delimiter,
            PathKind::Name,
            PathKind::Bracket,
            PathKind::Index,
            PathKind::Bracket,
        ]
    );
    let kinds: Vec<_> = read_regex(br"[^a]\d{2}|")
        .tokens
        .iter()
        .map(|t| t.kind)
        .collect();
    assert_eq!(
        kinds,
        [
            RegexKind::Bracket,
            RegexKind::Operator,
            RegexKind::Literal,
            RegexKind::Bracket,
            RegexKind::Escape,
            RegexKind::Quantifier,
            RegexKind::Alternation,
        ]
    );
}

#[test]
fn the_filter_check_reports_paths_and_patterns_in_text_order() {
    let filters: Json = serde_json::from_str(
        r#"{
            "rawAuditLogRecordPath": {"path": "$.é]", "isSet": true},
            "actor": {"mfa": {"equals": false}},
            "or": [
                {"rawAuditLogRecordPath": {"path": "a.b", "equals": ["(", "x"]}},
                {"actor": {"name": {"matchesRegex": ["ok", "a|*", "(?=a)"]}}}
            ]
        }"#,
    )
    .unwrap();
    let found: Vec<_> = check_filters(&filters)
        .into_iter()
        .map(|p| (p.code.as_str(), p.code.is_warning(), p.path, p.at))
        .collect();
    let want = [
        (
            "wiz_filter_path",
            false,
            ".rawAuditLogRecordPath.path",
            Some(3),
        ),
        ("wiz_filter_key", false, ".actor.mfa", None),
        (
            "wiz_filter_path_unusual",
            true,
            ".or.0.rawAuditLogRecordPath.path",
            Some(0),
        ),
        (
            "wiz_filter_regex",
            false,
            ".or.1.actor.name.matchesRegex.1",
            Some(2),
        ),
        (
            "wiz_filter_regex_unusual",
            true,
            ".or.1.actor.name.matchesRegex.2",
            Some(0),
        ),
    ];
    assert_eq!(
        found,
        want.map(|(code, warning, path, at)| (code, warning, path.to_owned(), at))
    );
}
