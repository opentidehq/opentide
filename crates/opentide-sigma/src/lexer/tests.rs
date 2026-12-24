use super::{EscapeFault, K, bad_escape, lex, read_escapes, split_condition, split_key};

/// The lexemes of `source`, each its kind and text.
fn lexed(source: &str) -> Vec<(K, &str)> {
    lex(source)
        .into_iter()
        .map(|l| {
            let range: std::ops::Range<usize> = l.range.into();
            (
                K::from_raw(l.kind),
                source.get(range).unwrap_or("<not a char boundary>"),
            )
        })
        .collect()
}

/// `split_condition`'s pieces of `text[..end]`, each its kind and text.
fn condition(text: &str, end: usize) -> Vec<(K, &str)> {
    let mut out = Vec::new();
    split_condition(&mut out, text.as_bytes(), 0, end);
    out.into_iter()
        .map(|l| {
            let range: std::ops::Range<usize> = l.range.into();
            (
                K::from_raw(l.kind),
                text.get(range).unwrap_or("<past the text>"),
            )
        })
        .collect()
}

#[test]
fn a_field_key_is_cut_at_its_pipes_and_an_empty_piece_has_no_token() {
    let key = |text: &'static str| -> Vec<(K, &'static str)> {
        let mut out = Vec::new();
        split_key(&mut out, text.as_bytes(), 0, text.len());
        out.into_iter()
            .map(|l| {
                let range: std::ops::Range<usize> = l.range.into();
                (K::from_raw(l.kind), text.get(range).unwrap_or("?"))
            })
            .collect()
    };
    assert_eq!(
        key("a|b|c"),
        [
            (K::FIELD_NAME, "a"),
            (K::PIPE, "|"),
            (K::MODIFIER, "b"),
            (K::PIPE, "|"),
            (K::MODIFIER, "c")
        ]
    );
    assert_eq!(key("a|"), [(K::FIELD_NAME, "a"), (K::PIPE, "|")]);
    assert_eq!(key("|b"), [(K::PIPE, "|"), (K::MODIFIER, "b")]);
    assert_eq!(key(""), []);
}

#[test]
fn a_multi_line_token_moves_the_line_start_past_its_last_break() {
    // The dash's column is counted from the start of the scalar's last line (4), so the
    // plain scalar after it goes on over a line indented 5 and stops at one indented 4.
    assert_eq!(
        lexed("\"a\nbc\" - x\n     y\n    z\n"),
        [
            (K::DQUOTED, "\"a\nbc\""),
            (K::WHITESPACE, " "),
            (K::DASH, "-"),
            (K::WHITESPACE, " "),
            (K::PLAIN, "x\n     y"),
            (K::NEWLINE, "\n"),
            (K::WHITESPACE, "    "),
            (K::PLAIN, "z"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_colon_before_a_flow_indicator_is_a_colon_only_in_a_flow() {
    assert_eq!(
        lexed("[a:]"),
        [
            (K::L_BRACK, "["),
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::R_BRACK, "]"),
        ]
    );
    assert_eq!(
        lexed("{a:,b}"),
        [
            (K::L_BRACE, "{"),
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::COMMA, ","),
            (K::PLAIN, "b"),
            (K::R_BRACE, "}"),
        ]
    );
}

#[test]
fn a_directive_starts_a_line_outside_a_flow() {
    assert_eq!(
        lexed("%YAML 1.2\n---\n"),
        [
            (K::DIRECTIVE, "%YAML 1.2"),
            (K::NEWLINE, "\n"),
            (K::DOC_START, "---"),
            (K::NEWLINE, "\n"),
        ]
    );
    // After a dash, and at a line's start inside a flow, a `%` is an error.
    assert_eq!(
        lexed("- %x"),
        [
            (K::DASH, "-"),
            (K::WHITESPACE, " "),
            (K::ERROR_TOKEN, "%"),
            (K::PLAIN, "x"),
        ]
    );
    assert_eq!(
        lexed("[\n%x]"),
        [
            (K::L_BRACK, "["),
            (K::NEWLINE, "\n"),
            (K::ERROR_TOKEN, "%"),
            (K::PLAIN, "x"),
            (K::R_BRACK, "]"),
        ]
    );
}

#[test]
fn a_line_break_is_two_bytes_only_as_cr_lf() {
    assert_eq!(
        lexed("a:\rb:\n\nc:\r\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::NEWLINE, "\r"),
            (K::PLAIN, "b"),
            (K::COLON, ":"),
            (K::NEWLINE, "\n"),
            (K::NEWLINE, "\n"),
            (K::PLAIN, "c"),
            (K::COLON, ":"),
            (K::NEWLINE, "\r\n"),
        ]
    );
}

#[test]
fn a_tab_indents_a_blank_or_comment_line_without_an_error() {
    assert_eq!(
        lexed("a:\n\t# c\n\t\n\tb\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::NEWLINE, "\n"),
            (K::WHITESPACE, "\t"),
            (K::COMMENT, "# c"),
            (K::NEWLINE, "\n"),
            (K::WHITESPACE, "\t"),
            (K::NEWLINE, "\n"),
            (K::ERROR_TOKEN, "\t"),
            (K::PLAIN, "b"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_tag_stops_at_a_flow_indicator_only_in_a_flow() {
    assert_eq!(
        lexed("!a,b c"),
        [(K::TAG, "!a,b"), (K::WHITESPACE, " "), (K::PLAIN, "c")]
    );
    assert_eq!(
        lexed("[!a,b]"),
        [
            (K::L_BRACK, "["),
            (K::TAG, "!a"),
            (K::COMMA, ","),
            (K::PLAIN, "b"),
            (K::R_BRACK, "]"),
        ]
    );
}

#[test]
fn a_key_in_a_flow_leaves_the_indentation_after_it_alone() {
    // `foo` is at the top level: a line indented by one goes on with it, as if `a` (at
    // column 1, in the flow) were not there.
    assert_eq!(
        lexed("{a: 1}\nfoo\n bar"),
        [
            (K::L_BRACE, "{"),
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::PLAIN, "1"),
            (K::R_BRACE, "}"),
            (K::NEWLINE, "\n"),
            (K::PLAIN, "foo\n bar"),
        ]
    );
}

#[test]
fn a_quoted_key_that_began_on_a_line_above_is_at_column_zero() {
    // Its value goes on over a line indented by one, though the key starts at column 2.
    for key in ["\"a\nb\"", "&x \"a\nb\""] {
        assert_eq!(
            lexed(&format!("  {key}: c\n d")).last(),
            Some(&(K::PLAIN, "c\n d")),
            "{key:?}"
        );
    }
}

#[test]
fn a_colon_glued_to_a_flows_bracket_is_text() {
    // Only a quoted scalar's colon needs no blank after it.
    assert_eq!(
        lexed("[[a]:b, 'c':d]"),
        [
            (K::L_BRACK, "["),
            (K::L_BRACK, "["),
            (K::PLAIN, "a"),
            (K::R_BRACK, "]"),
            (K::PLAIN, ":b"),
            (K::COMMA, ","),
            (K::WHITESPACE, " "),
            (K::SQUOTED, "'c'"),
            (K::COLON, ":"),
            (K::PLAIN, "d"),
            (K::R_BRACK, "]"),
        ]
    );
}

#[test]
fn a_plain_scalar_goes_on_past_every_kind_of_blank_line() {
    // Each break before the last line, and that line's own indentation, which decides
    // whether it goes on (`b` is deeper than the key `k`, at the margin it is not).
    for breaks in ["\n", "\r", "\r\n", "\n\n", "\n\r", "\r\n\r\n", "\n \t\r\n"] {
        let on = format!("a{breaks} b");
        assert_eq!(
            lexed(&format!("k: {on}")),
            [
                (K::PLAIN, "k"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::PLAIN, on.as_str()),
            ],
            "{breaks:?}"
        );
        assert_eq!(
            lexed(&format!("k: a{breaks}b")).get(3),
            Some(&(K::PLAIN, "a")),
            "{breaks:?}"
        );
    }
}

#[test]
fn a_block_header_takes_at_most_two_indicators() {
    assert_eq!(lexed("|+-1"), [(K::BLOCK_HEADER, "|+-"), (K::PLAIN, "1")]);
}

#[test]
fn a_hexadecimal_escape_takes_no_sign() {
    assert_eq!(super::read_escapes(r"\x+1", None), r"\x+1");
    assert_eq!(super::read_escapes(r"\u+041", None), r"\u+041");
    assert_eq!(super::read_escapes(r"\x41\u0042", None), "AB");
}

/// `body` with its escapes read, and where each byte of the result stands.
fn read(body: &str) -> (String, Vec<usize>) {
    let mut at = Vec::new();
    let text = read_escapes(body, Some(&mut at));
    assert_eq!(read_escapes(body, None), text, "{body:?}");
    (text, at)
}

/// The escapes of one character, each with what PyYAML reads it as.
const NAMED: [(char, char); 18] = [
    ('0', '\0'),
    ('a', '\u{7}'),
    ('b', '\u{8}'),
    ('t', '\t'),
    ('\t', '\t'),
    ('n', '\n'),
    ('v', '\u{b}'),
    ('f', '\u{c}'),
    ('r', '\r'),
    ('e', '\u{1b}'),
    (' ', ' '),
    ('"', '"'),
    ('\\', '\\'),
    ('/', '/'),
    ('N', '\u{85}'),
    ('_', '\u{a0}'),
    ('L', '\u{2028}'),
    ('P', '\u{2029}'),
];

#[test]
fn every_named_escape_is_the_character_it_stands_for() {
    for (marker, c) in NAMED {
        let body = format!("x\\{marker}y");
        let mut at = vec![0];
        at.extend(vec![1; c.len_utf8()]);
        at.extend([3, 4]);
        assert_eq!(read(&body), (format!("x{c}y"), at), "{marker:?}");
        assert_eq!(bad_escape(&body), None, "{marker:?}");
    }
}

#[test]
fn every_other_escape_is_unknown() {
    let known = |c: char| {
        NAMED.iter().any(|&(marker, _)| marker == c)
            || matches!(c, 'x' | 'u' | 'U' | '\n' | '\r' | '\u{85}')
    };
    for c in ('\u{1}'..='\u{ff}')
        .chain(['€', '😀'])
        .filter(|&c| !known(c))
    {
        let body = format!("x\\{c}y");
        assert_eq!(
            bad_escape(&body),
            Some((1..2 + c.len_utf8(), EscapeFault::Unknown)),
            "{c:?}"
        );
        // It is kept as written.
        assert_eq!(read(&body).0, body, "{c:?}");
    }
    assert_eq!(bad_escape("a\\"), Some((1..2, EscapeFault::Unknown)));
    assert_eq!(read("a\\"), ("a\\".to_owned(), vec![0, 1, 2]));
}

#[test]
fn a_numbered_escape_takes_all_its_digits_and_no_more() {
    for (body, text, at) in [
        (r"\x413", "A3", vec![0, 4, 5]),
        (r"\xe9.", "é.", vec![0, 0, 4, 5]),
        (r"\xE9", "é", vec![0, 0, 4]),
        (r"\u00413", "A3", vec![0, 6, 7]),
        (r"\u20aC", "€", vec![0, 0, 0, 6]),
        (r"\U000000413", "A3", vec![0, 10, 11]),
        (r"-\U0001F600", "-😀", vec![0, 1, 1, 1, 1, 11]),
        // The characters around the surrogates, and the last one.
        (r"\uD7FF", "\u{d7ff}", vec![0, 0, 0, 6]),
        (r"\uE000", "\u{e000}", vec![0, 0, 0, 6]),
        (r"\U0010FFFF", "\u{10ffff}", vec![0, 0, 0, 0, 10]),
        // A decoded backslash starts no escape.
        (r"\x5cn", r"\n", vec![0, 4, 5]),
        (r"\\n", r"\n", vec![0, 2, 3]),
    ] {
        assert_eq!(read(body), (text.to_owned(), at), "{body}");
        assert_eq!(bad_escape(body), None, "{body}");
    }
}

#[test]
fn a_numbered_escape_without_its_digits_or_a_character_is_refused() {
    use EscapeFault::{Digits, NoCharacter};
    for (body, at, fault) in [
        (r"a\x", 1..3, Digits(2)),
        (r"a\x4", 1..4, Digits(2)),
        (r"a\x4g", 1..4, Digits(2)),
        (r"a\x+1", 1..3, Digits(2)),
        (r"a\x4é", 1..4, Digits(2)),
        (r"a\u004", 1..6, Digits(4)),
        (r"a\u004g", 1..6, Digits(4)),
        (r"a\U0000004", 1..10, Digits(8)),
        (r"a\U0000004g", 1..10, Digits(8)),
        (r"a\uD800b", 1..7, NoCharacter),
        (r"a\uDFFFb", 1..7, NoCharacter),
        (r"a\uD83D\uDE00", 1..7, NoCharacter),
        (r"a\U0000D800b", 1..11, NoCharacter),
        (r"a\U00110000b", 1..11, NoCharacter),
        (r"a\UFFFFFFFFb", 1..11, NoCharacter),
        // The first one, past the good ones before it.
        (r"\\\x41é\q\x", 8..10, EscapeFault::Unknown),
    ] {
        assert_eq!(bad_escape(body), Some((at, fault)), "{body}");
    }
    assert_eq!(read(r"a\uD800b").0, r"a\uD800b");
}

#[test]
fn an_escaped_line_break_folds_as_pyyaml_folds_it() {
    for (body, text, at) in [
        ("a\\\nb", "ab", vec![0, 3, 4]),
        ("a\\\n \t b", "ab", vec![0, 6, 7]),
        ("a\\\r\n  b", "ab", vec![0, 6, 7]),
        ("a\\\r  b", "ab", vec![0, 5, 6]),
        ("a\\\u{85} b", "ab", vec![0, 5, 6]),
        ("a\\\u{2028} b", "ab", vec![0, 6, 7]),
        ("a\\\u{2029}b", "ab", vec![0, 5, 6]),
        // The blanks before the backslash stay, and those an escape spells after it.
        ("a \\\n  b", "a b", vec![0, 1, 6, 7]),
        ("a\\\n  \\  b", "a  b", vec![0, 5, 7, 8, 9]),
        // Each line break after it is one, and the blanks around them are none.
        ("a\\\n\nb", "a\nb", vec![0, 3, 4, 5]),
        ("a\\\n  \t \n  b", "a\nb", vec![0, 7, 10, 11]),
        ("a\\\r\n\r\n b", "a\nb", vec![0, 4, 7, 8]),
        ("a\\\r\r b", "a\nb", vec![0, 3, 5, 6]),
        (
            "\\\n\u{2028}\u{2029}\u{85}b",
            "\u{2028}\u{2029}\nb",
            vec![2, 2, 2, 5, 5, 5, 8, 10, 11],
        ),
        // At either end, and alone.
        ("\\\n  b", "b", vec![4, 5]),
        ("a\\\n  ", "a", vec![0, 5]),
        ("\\\n ", "", vec![3]),
    ] {
        assert_eq!(read(body), (text.to_owned(), at), "{body:?}");
        assert_eq!(bad_escape(body), None, "{body:?}");
    }
}

#[test]
fn each_fault_has_its_message() {
    for (fault, message) in [
        (
            EscapeFault::Unknown,
            "unknown escape in a double-quoted string (a backslash is written `\\\\`, or in single quotes)",
        ),
        (
            EscapeFault::Digits(2),
            "expected 2 hexadecimal digits after `\\x`",
        ),
        (
            EscapeFault::Digits(4),
            "expected 4 hexadecimal digits after `\\u`",
        ),
        (
            EscapeFault::Digits(8),
            "expected 8 hexadecimal digits after `\\U`",
        ),
        (
            EscapeFault::NoCharacter,
            "the escape's number is no Unicode character",
        ),
    ] {
        assert_eq!(fault.message(), message);
    }
}

#[test]
fn a_sigil_without_a_name_is_an_error() {
    assert_eq!(
        lexed("- & *\n- &a *b\n"),
        [
            (K::DASH, "-"),
            (K::WHITESPACE, " "),
            (K::ERROR_TOKEN, "&"),
            (K::WHITESPACE, " "),
            (K::ERROR_TOKEN, "*"),
            (K::NEWLINE, "\n"),
            (K::DASH, "-"),
            (K::WHITESPACE, " "),
            (K::ANCHOR, "&a"),
            (K::WHITESPACE, " "),
            (K::ALIAS, "*b"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_top_level_plain_scalar_goes_on_at_the_margin() {
    assert_eq!(lexed("a\nb\n"), [(K::PLAIN, "a\nb"), (K::NEWLINE, "\n")]);
    // An indented `---` is text of the scalar, a `---` at the margin a marker.
    assert_eq!(
        lexed("- a\n  --- b\n---\n"),
        [
            (K::DASH, "-"),
            (K::WHITESPACE, " "),
            (K::PLAIN, "a\n  --- b"),
            (K::NEWLINE, "\n"),
            (K::DOC_START, "---"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_block_body_starts_after_its_headers_line_break() {
    assert_eq!(
        lexed("a: |\n\n  x\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::BLOCK_HEADER, "|"),
            (K::NEWLINE, "\n"),
            (K::BLOCK_BODY, "\n  x"),
            (K::NEWLINE, "\n"),
        ]
    );
    assert_eq!(
        lexed("a: |\r  x\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::BLOCK_HEADER, "|"),
            (K::NEWLINE, "\r"),
            (K::BLOCK_BODY, "  x"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_condition_reads_cr_lf_as_one_break_inside_its_range() {
    // The break at offset 1: an end moved back from it underflows, never loops.
    assert_eq!(
        condition("a\r\nb", 4),
        [(K::NAME, "a"), (K::NEWLINE, "\r\n"), (K::NAME, "b")]
    );
    // The range ends between the `\r` and the `\n`: the break is the `\r` alone.
    assert_eq!(
        condition("abc\r\n", 4),
        [(K::NAME, "abc"), (K::NEWLINE, "\r")]
    );
}

#[test]
fn a_question_mark_is_an_explicit_key_only_in_a_block_before_a_blank() {
    assert_eq!(lexed("?x"), [(K::PLAIN, "?x")]);
    assert_eq!(
        lexed("[? a]"),
        [(K::L_BRACK, "["), (K::PLAIN, "? a"), (K::R_BRACK, "]")]
    );
}

#[test]
fn a_colon_right_after_a_quote_or_before_a_bracket_is_text_in_a_block() {
    assert_eq!(lexed("\"a\":x"), [(K::DQUOTED, "\"a\""), (K::PLAIN, ":x")]);
    assert_eq!(
        lexed("a: :]"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::PLAIN, ":]"),
        ]
    );
}

#[test]
fn a_block_header_has_a_body_only_before_a_line_break_or_a_comment() {
    // `#` right after the header is no comment, and text after a blank no body.
    assert_eq!(
        lexed("a: |#\n  x\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::BLOCK_HEADER, "|"),
            (K::COMMENT, "#"),
            (K::NEWLINE, "\n"),
            (K::WHITESPACE, "  "),
            (K::PLAIN, "x"),
            (K::NEWLINE, "\n"),
        ]
    );
    assert_eq!(
        lexed("a: | x\n  y\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::BLOCK_HEADER, "|"),
            (K::WHITESPACE, " "),
            (K::PLAIN, "x\n  y"),
            (K::NEWLINE, "\n"),
        ]
    );
    // A comment after a blank leaves the body to the next lines.
    let body = lexed("a: | #c\n  x\n");
    assert!(body.contains(&(K::COMMENT, "#c")), "{body:?}");
    assert!(
        body.iter()
            .any(|(k, t)| *k == K::BLOCK_BODY && t.contains('x')),
        "{body:?}"
    );
}

#[test]
fn a_comparison_takes_an_equals_sign_only_right_after_it_and_in_range() {
    assert_eq!(
        condition("a<b", 3),
        [(K::NAME, "a"), (K::LT, "<"), (K::NAME, "b")]
    );
    assert_eq!(
        condition("a<=b", 4),
        [(K::NAME, "a"), (K::LT_EQ, "<="), (K::NAME, "b")]
    );
    // The `=` past the condition's end is not the comparison's.
    assert_eq!(condition("a<=", 2), [(K::NAME, "a"), (K::LT, "<")]);
}

#[test]
fn a_run_of_junk_stops_at_a_word_or_a_structural_byte() {
    assert_eq!(
        condition("a !! b", 6),
        [
            (K::NAME, "a"),
            (K::WHITESPACE, " "),
            (K::COND_JUNK, "!!"),
            (K::WHITESPACE, " "),
            (K::NAME, "b"),
        ]
    );
    assert_eq!(condition("!b", 2), [(K::COND_JUNK, "!"), (K::NAME, "b")]);
}

#[test]
fn a_single_quoted_body_reads_a_doubled_quote_as_one() {
    assert_eq!(super::read_quotes("a''b", None), "a'b");
    assert_eq!(super::read_quotes("ab", None), "ab");
    assert_eq!(super::read_quotes("", None), "");
}

#[test]
fn a_colon_without_a_blank_after_it_starts_a_plain_scalar() {
    assert_eq!(
        lexed("a: :x\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::PLAIN, ":x"),
            (K::NEWLINE, "\n"),
        ]
    );
    // In a flow collection, a quoted key's colon needs no blank.
    assert_eq!(
        lexed("{\"a\":b}\n"),
        [
            (K::L_BRACE, "{"),
            (K::DQUOTED, "\"a\""),
            (K::COLON, ":"),
            (K::PLAIN, "b"),
            (K::R_BRACE, "}"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_dash_is_an_entry_only_in_a_block_and_before_a_blank() {
    assert_eq!(lexed("-x\n"), [(K::PLAIN, "-x"), (K::NEWLINE, "\n")]);
    assert_eq!(
        lexed("[- a]\n"),
        [
            (K::L_BRACK, "["),
            (K::PLAIN, "- a"),
            (K::R_BRACK, "]"),
            (K::NEWLINE, "\n"),
        ]
    );
    assert_eq!(
        lexed("- a\n"),
        [
            (K::DASH, "-"),
            (K::WHITESPACE, " "),
            (K::PLAIN, "a"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_verbatim_tag_runs_to_its_closing_angle_bracket() {
    assert_eq!(
        lexed("a: !<tag:x> b\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::TAG, "!<tag:x>"),
            (K::WHITESPACE, " "),
            (K::PLAIN, "b"),
            (K::NEWLINE, "\n"),
        ]
    );
}

/// The text of the one plain scalar after `a: `.
fn value(source: &str) -> Vec<(K, &str)> {
    lexed(source).into_iter().skip(3).collect()
}

#[test]
fn a_plain_scalar_goes_on_over_indented_lines() {
    assert_eq!(
        value("a: b\n  c\n"),
        [(K::PLAIN, "b\n  c"), (K::NEWLINE, "\n")]
    );
    // Blanks, a tab among them, at the end of the line.
    assert_eq!(
        value("a: b \t \n  c\n"),
        [(K::PLAIN, "b \t \n  c"), (K::NEWLINE, "\n")]
    );
    // A blank line inside it.
    assert_eq!(
        value("a: b\n\n  c\n"),
        [(K::PLAIN, "b\n\n  c"), (K::NEWLINE, "\n")]
    );
    // A tab after the indentation's spaces.
    assert_eq!(
        value("a: b\n \tc\n"),
        [(K::PLAIN, "b\n \tc"), (K::NEWLINE, "\n")]
    );
    // A line indented by a tab alone is not indented: the scalar ends.
    assert_eq!(
        value("a: b\n\tc\n"),
        [
            (K::PLAIN, "b"),
            (K::NEWLINE, "\n"),
            (K::ERROR_TOKEN, "\t"),
            (K::PLAIN, "c"),
            (K::NEWLINE, "\n"),
        ]
    );
}

#[test]
fn a_plain_scalar_in_a_flow_goes_on_over_a_line_that_starts_with_text() {
    assert!(lexed("a: [b\n  c]\n").contains(&(K::PLAIN, "b\n  c")));
    // A line that starts with a flow indicator ends it.
    assert!(lexed("a: [b\n  ]\n").contains(&(K::PLAIN, "b")));
}

#[test]
fn a_key_with_blanks_before_its_colon_sets_the_column_of_its_value() {
    // `a`'s column (2) bounds its value: the next line at 2 is no continuation of `b`.
    let key = lexed("x:\n  a : b\n  c\n");
    assert!(key.contains(&(K::PLAIN, "b")), "{key:?}");
    assert!(!key.contains(&(K::PLAIN, "b\n  c")), "{key:?}");
}

#[test]
fn a_document_marker_ends_a_block_scalar_at_the_margin() {
    for (source, marker, kind) in [
        ("--- |\nfoo\n---\nbar\n", "---", K::DOC_START),
        ("--- |\nfoo\n...\nbar\n", "...", K::DOC_END),
    ] {
        assert_eq!(
            lexed(source),
            [
                (K::DOC_START, "---"),
                (K::WHITESPACE, " "),
                (K::BLOCK_HEADER, "|"),
                (K::NEWLINE, "\n"),
                (K::BLOCK_BODY, "foo"),
                (K::NEWLINE, "\n"),
                (kind, marker),
                (K::NEWLINE, "\n"),
                (K::PLAIN, "bar"),
                (K::NEWLINE, "\n"),
            ],
            "{source:?}"
        );
    }
}

#[test]
fn a_block_body_is_indented_deeper_than_its_key() {
    assert_eq!(
        lexed("a: |\nb: 1\n"),
        [
            (K::PLAIN, "a"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::BLOCK_HEADER, "|"),
            (K::NEWLINE, "\n"),
            (K::PLAIN, "b"),
            (K::COLON, ":"),
            (K::WHITESPACE, " "),
            (K::PLAIN, "1"),
            (K::NEWLINE, "\n"),
        ]
    );
    assert_eq!(
        lexed("a: |\n b\n").get(4..),
        Some(
            [
                (K::NEWLINE, "\n"),
                (K::BLOCK_BODY, " b"),
                (K::NEWLINE, "\n")
            ]
            .as_slice()
        )
    );
}

#[test]
fn an_indentation_indicator_sets_the_bodys_indentation() {
    assert_eq!(
        lexed("--- |2\n  a\n b\n").get(4..6),
        Some([(K::BLOCK_BODY, "  a"), (K::NEWLINE, "\n")].as_slice())
    );
    assert_eq!(
        lexed("--- |1\n  a\n b\n").get(4..6),
        Some([(K::BLOCK_BODY, "  a\n b"), (K::NEWLINE, "\n")].as_slice())
    );
}

#[test]
fn three_dashes_or_dots_before_text_are_no_marker() {
    for (source, body) in [
        ("--- |\nfoo\n...x\n", "foo\n...x"),
        ("--- |\nfoo\n---x\n", "foo\n---x"),
    ] {
        assert_eq!(
            lexed(source).get(4..),
            Some([(K::BLOCK_BODY, body), (K::NEWLINE, "\n")].as_slice()),
            "{source:?}"
        );
    }
}

#[test]
fn a_block_body_reads_every_kind_of_line_break() {
    for (source, body, last) in [
        ("--- |\n a\n\r b\n", " a\n\r b", "\n"),
        ("--- |\n a\r b\n", " a\r b", "\n"),
        ("--- |\r\n a\r\n b\r\n", " a\r\n b", "\r\n"),
    ] {
        let lexemes = lexed(source);
        assert_eq!(
            lexemes.get(4..),
            Some([(K::BLOCK_BODY, body), (K::NEWLINE, last)].as_slice()),
            "{source:?}"
        );
    }
}

#[test]
fn a_condition_piece_stays_inside_its_scalar() {
    // `}` would be junk, but it is past the end of the condition.
    assert_eq!(condition("a!}", 2), [(K::NAME, "a"), (K::COND_JUNK, "!")]);
    assert_eq!(condition("a<=", 2), [(K::NAME, "a"), (K::LT, "<")]);
    assert_eq!(condition("a<=", 3), [(K::NAME, "a"), (K::LT_EQ, "<=")]);
    // The `=` before a `<` is its own piece.
    assert_eq!(
        condition("a =<1", 5),
        [
            (K::NAME, "a"),
            (K::WHITESPACE, " "),
            (K::EQ, "="),
            (K::LT, "<"),
            (K::NAME, "1"),
        ]
    );
    assert_eq!(condition(">=2", 3), [(K::GT_EQ, ">="), (K::NAME, "2")]);
}
