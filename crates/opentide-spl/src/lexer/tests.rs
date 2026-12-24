use super::*;

fn kinds(source: &str) -> Vec<(K, &str)> {
    lex(source)
        .iter()
        .filter(|l| l.kind != K::WHITESPACE.raw())
        .map(|l| {
            let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(l.kind);
            (
                kind,
                source.get(std::ops::Range::<usize>::from(l.range)).unwrap(),
            )
        })
        .collect()
}

#[test]
fn a_search_is_words_and_operators() {
    assert_eq!(
        kinds("index=main user!=bob*"),
        vec![
            (K::IDENT, "index"),
            (K::EQ, "="),
            (K::IDENT, "main"),
            (K::IDENT, "user"),
            (K::NE, "!="),
            (K::GLOB_TOKEN, "bob*"),
        ]
    );
}

/// `==`, `=>`, `=<` and `<>` are one operator each in a search. In the arguments of a command
/// that takes neither a search nor an expression (`dedup`) they are their two characters, and
/// `<=`, `=` and `<`, operators everywhere, are read whole.
#[test]
fn the_loose_comparisons_of_a_search_are_two_tokens_in_plain_arguments() {
    for (operator, whole, halves) in [
        ("==", K::EQ2, [(K::EQ, "="), (K::EQ, "=")]),
        ("=>", K::EQ_GT, [(K::EQ, "="), (K::GT, ">")]),
        ("=<", K::EQ_LT, [(K::EQ, "="), (K::LT, "<")]),
        ("<>", K::LT_GT, [(K::LT, "<"), (K::GT, ">")]),
    ] {
        assert_eq!(
            kinds(&format!("index=web status{operator}500")).get(4),
            Some(&(whole, operator)),
            "{operator} in a search"
        );
        assert_eq!(
            kinds(&format!("| dedup host status{operator}500")).get(4..6),
            Some(halves.as_slice()),
            "{operator} in the arguments of a command"
        );
    }
    for (operator, kind) in [("<=", K::LE), ("=", K::EQ), ("<", K::LT)] {
        assert_eq!(
            kinds(&format!("| dedup host status{operator}500")).get(4..),
            Some([(kind, operator), (K::NUMBER_TOKEN, "500")].as_slice()),
            "{operator} in the arguments of a command"
        );
    }
}

/// #4030: Splunk reads `a=*\"privileged\":true*` as one term: a `"` that a backslash
/// escapes belongs to its word. The backslashes are read as pairs from the word's start,
/// so `\\"` ends the word and the `"` opens a string, as Splunk's own parser reads it
/// ("Unbalanced quotes" for `a=x\\"y`, none for `a=x\\\"y`).
#[test]
fn a_quote_a_backslash_escapes_stays_in_its_word() {
    assert_eq!(
        kinds(r#"k=*\"privileged\":true*"#),
        vec![
            (K::IDENT, "k"),
            (K::EQ, "="),
            (K::GLOB_TOKEN, r#"*\"privileged\":true*"#),
        ]
    );
    assert_eq!(
        kinds(r#"\"x\" a"#),
        vec![(K::SEARCH_WORD_TOKEN, r#"\"x\""#), (K::IDENT, "a"),]
    );
    // One backslash escapes the quote, two do not, three do.
    assert_eq!(kinds(r#"a\"b"#), vec![(K::SEARCH_WORD_TOKEN, r#"a\"b"#)]);
    assert_eq!(
        kinds(r#"a\\"b c"#),
        vec![
            (K::SEARCH_WORD_TOKEN, r"a\\"),
            (K::ERROR_TOKEN, "\""),
            (K::IDENT, "b"),
            (K::IDENT, "c"),
        ]
    );
    assert_eq!(
        kinds(r#"a\\\"b"#),
        vec![(K::SEARCH_WORD_TOKEN, r#"a\\\"b"#)]
    );
    // A quote after another word byte or a space is not escaped.
    assert_eq!(
        kinds(r#"a\ "b""#),
        vec![(K::SEARCH_WORD_TOKEN, r"a\"), (K::STRING_TOKEN, r#""b""#),]
    );
}

#[test]
fn eval_splits_names_a_command_argument_keeps() {
    assert_eq!(
        kinds("| eval x=a-b"),
        vec![
            (K::PIPE, "|"),
            (K::IDENT, "eval"),
            (K::IDENT, "x"),
            (K::EQ, "="),
            (K::IDENT, "a"),
            (K::MINUS, "-"),
            (K::IDENT, "b"),
        ]
    );
    assert_eq!(
        kinds("| table a-b")[2],
        (K::FIELD_WORD, "a-b"),
        "a field name keeps its dash outside eval"
    );
}

#[test]
fn a_call_in_an_aggregate_takes_expressions_below_the_top() {
    let tokens = kinds("| stats sum(a-b) as s, count(eval(x-1))");
    assert!(tokens.contains(&(K::FIELD_WORD, "a-b")), "{tokens:?}");
    assert!(tokens.contains(&(K::MINUS, "-")), "{tokens:?}");
}

#[test]
fn a_subsearch_is_a_stage_of_its_own() {
    let tokens = kinds("| eval a=1 | search x=[ search b-c ]");
    assert!(tokens.contains(&(K::FIELD_WORD, "b-c")), "{tokens:?}");
    let tokens = kinds("| where [ | inputlookup t.csv ] | table a-b");
    assert!(tokens.contains(&(K::FIELD_WORD, "a-b")), "{tokens:?}");
}

#[test]
fn comments_macros_and_strings() {
    assert_eq!(
        kinds("```c ` ``` `m(1)` \"a\\\"b\" 'c' `x`"),
        vec![
            (K::COMMENT, "```c ` ```"),
            (K::MACRO_TOKEN, "`m(1)`"),
            (K::STRING_TOKEN, "\"a\\\"b\""),
            (K::STRING_TOKEN, "'c'"),
            (K::MACRO_TOKEN, "`x`"),
        ]
    );
    assert_eq!(kinds("\"open")[0].0, K::ERROR_TOKEN);
    assert_eq!(kinds("``x`")[0].0, K::ERROR_TOKEN);
}

/// A comment ends where the lexer ends it, for the text scanners too: the lint and
/// the scans of `scan` hide a comment's bytes by `skip_comment`, and a closing run of
/// four or more backticks is one lexeme, so a macro glued to it is not its opener
/// (#2828: `skip_comment` ended after the first three and read `` `m` `` as a macro).
#[test]
fn skip_comment_ends_a_comment_where_the_lexer_does() {
    let bodies = ["", "a", " x ", "a`", "a``", "`a"];
    let tails = ["", "x", "`m` *foo*", " `m`", "````"];
    let mut checked = 0;
    for open in 3..=8 {
        for close in 0..=8 {
            for body in bodies {
                for tail in tails {
                    let text = format!("{}{body}{}{tail}", "`".repeat(open), "`".repeat(close));
                    let Some((Tick::Comment, end)) = scan_tick(&text) else {
                        continue;
                    };
                    assert_eq!(
                        crate::scan::skip_comment(&text, 0, text.len()),
                        Some(end),
                        "{text:?}"
                    );
                    // Bounded by a stage's end inside the comment: no further than it.
                    for stop in 0..=text.len() {
                        let bounded = crate::scan::skip_comment(&text, 0, stop);
                        assert!(bounded.is_none_or(|n| n <= stop), "{text:?} up to {stop}");
                        if stop >= end {
                            assert_eq!(bounded, Some(end), "{text:?} up to {stop}");
                        }
                    }
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 500, "{checked} comments compared");
    // The tree agrees: the macro glued to a four-backtick close is no macro.
    let tokens = kinds("```note````m` x");
    assert_eq!(tokens[0], (K::COMMENT, "```note````"), "{tokens:?}");
}

/// What the lexer reads at the backtick at `at` of `text[..end]`, as `skip_hidden` answers:
/// the end of a comment or a macro, `None` for a stray backtick.
fn lexer_tick(text: &str, at: usize, end: usize) -> Option<usize> {
    scan_tick(text.get(at..end)?).map(|(_, len)| at + len)
}

/// The text scanners read comments and macros as the lexer does (#2828, #2840): at every
/// backtick of every text over an alphabet that makes all the shapes (runs of backticks, a
/// name, parentheses, a character that is none), and at every end it may be cut at.
#[test]
fn skip_hidden_reads_a_backtick_as_the_lexer_does() {
    let alphabet = ['`', 'a', '(', ')', '-'];
    let mut texts: Vec<String> = vec![String::new()];
    let mut start = 0;
    let mut compared = 0usize;
    for length in 1..=8 {
        let end = texts.len();
        for i in start..end {
            for c in alphabet {
                let mut text = texts[i].clone();
                text.push(c);
                texts.push(text);
            }
        }
        start = end;
        for text in &texts[start..] {
            for (at, _) in text.match_indices('`') {
                // Every end for the short texts, the whole text for the long.
                let ends: Vec<usize> = if length <= 6 {
                    (at + 1..=text.len()).collect()
                } else {
                    vec![text.len()]
                };
                for end in ends {
                    assert_eq!(
                        crate::scan::skip_hidden(text, at, end),
                        lexer_tick(text, at, end),
                        "{text:?} at {at} up to {end}"
                    );
                    compared += 1;
                }
            }
        }
    }
    assert!(compared > 500_000, "{compared} comparisons");
}

/// The name class of a macro, byte by byte: every ASCII byte, and a character that is none,
/// in each place a name byte can stand (first, last, and before its arguments).
#[test]
fn a_macros_name_class_is_the_lexers() {
    let mut compared = 0;
    let bytes = (0u8..128).map(char::from).chain(['é', '\u{1F600}']);
    for c in bytes {
        for text in [
            format!("`{c}`"),
            format!("`a{c}`"),
            format!("`{c}b`"),
            format!("`a{c}b`"),
            format!("`{c}(x)`"),
            format!("`a{c}(x)`"),
            format!("`a({c})`"),
            format!("`a(x){c}`"),
        ] {
            assert_eq!(
                crate::scan::skip_hidden(&text, 0, text.len()),
                lexer_tick(&text, 0, text.len()),
                "{text:?}"
            );
            compared += 1;
        }
    }
    assert_eq!(compared, 130 * 8);
}

/// The same at random over a wider alphabet (quotes, a backslash, a line break): wherever the
/// lexer reads a closed `"` string, the scan ends it at the same byte. (An unclosed one is
/// read to the end of the text by the scanners and not at all by the lexer: #2827's `perf`
/// reads it as the lexer does, and the plan's scans, which only skip, keep the old end.)
#[test]
fn skip_hidden_ends_a_closed_string_where_the_lexer_does() {
    // A backslash too (#2916): one before a line break takes nothing, and
    // the string is unclosed there.
    let alphabet: Vec<char> = "`\"'a( )-\n_\\".chars().collect();
    let mut seed: u32 = 99;
    let mut compared = 0;
    for _ in 0..60_000 {
        let mut text = String::new();
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        for _ in 0..=((seed >> 16) % 18) {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            text.push(alphabet[((seed >> 16) as usize) % alphabet.len()]);
        }
        for (at, _) in text.match_indices(['`', '"']) {
            let rest = text.get(at..).unwrap();
            if rest.starts_with('"') {
                let mut miss = [(0, 0); 2];
                if let Some(len) = string_reference(rest, false, &mut miss, 0) {
                    assert_eq!(
                        crate::scan::skip_hidden(&text, at, text.len()),
                        Some(at + len),
                        "{text:?} at {at}"
                    );
                    compared += 1;
                } else {
                    // Unclosed for the lexer: the scanners read it to the end.
                    assert_eq!(
                        crate::scan::skip_hidden(&text, at, text.len()),
                        Some(text.len()),
                        "{text:?} at {at}, unclosed"
                    );
                }
            } else {
                assert_eq!(
                    crate::scan::skip_hidden(&text, at, text.len()),
                    lexer_tick(&text, at, text.len()),
                    "{text:?} at {at}"
                );
            }
        }
    }
    assert!(compared > 2_000, "{compared} closed strings compared");
}

#[test]
fn a_directive_takes_raw_text() {
    let tokens = kinds("TERM(EventID=4688) x=1");
    assert_eq!(
        tokens[..4],
        [
            (K::IDENT, "TERM"),
            (K::L_PAREN, "("),
            (K::TERM_TEXT_TOKEN, "EventID=4688"),
            (K::R_PAREN, ")"),
        ]
    );
    assert_eq!(tokens[4], (K::IDENT, "x"), "the group stack is balanced");
    let open = kinds("TERM(a b");
    assert_eq!(open[2], (K::TERM_TEXT_TOKEN, "a"));
    assert_eq!(open[3], (K::IDENT, "b"));
}

#[test]
fn signs_split_in_fields_and_sort() {
    let tokens = kinds("| sort -lt, +x");
    assert_eq!(tokens[2], (K::MINUS, "-"));
    assert_eq!(tokens[3], (K::IDENT, "lt"));
    assert_eq!(kinds("| fields - a")[2], (K::MINUS, "-"));
    assert_eq!(kinds("earliest=-1h@h")[2], (K::SEARCH_WORD_TOKEN, "-1h@h"));
}

#[test]
fn a_signed_word_may_start_with_any_character() {
    // The nightly fuzzer (crash-fd275c9b): `slice[1..]` cut inside the
    // first character of a word in `dedup`, `fields` or `sort`.
    for source in [
        "| dedup \u{70f}+a",
        "| sort \u{e9}+x",
        "| fields \u{1f600}+",
        "| dedup \u{70f}",
    ] {
        let lexemes = lex(source);
        assert_eq!(
            lexemes.last().map(|l| usize::from(l.range.end())),
            Some(source.len()),
            "{source:?}"
        );
    }
}

#[test]
fn every_byte_is_in_a_lexeme() {
    for source in [
        "",
        "|",
        "a \u{a0}\u{3000}b",
        "x=\"é\" `m` ```",
        "[[[ ((( ]]] )))",
        "| eval {f}=<<FIELD>> + $tok$",
        "TERM(\"a",
    ] {
        let lexemes = lex(source);
        let mut end = 0usize;
        for l in &lexemes {
            assert_eq!(usize::from(l.range.start()), end, "{source:?}");
            end = usize::from(l.range.end());
            assert!(source.is_char_boundary(end), "{source:?}");
        }
        assert_eq!(end, source.len(), "{source:?}");
    }
}

/// The capped length answers what a macro asks of it: whether the text is
/// no longer than `cap`. Every text of up to seven characters over the
/// ones that end it, quote it, glue it or are none of those, at every cap.
#[test]
fn the_capped_text_length_answers_whether_it_is_over_the_cap() {
    let alphabet = ['`', '"', '\\', ')', '|', 'a', ' ', 'é'];
    for len in 0..=7_u32 {
        for n in 0..alphabet.len().pow(len) {
            let text: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            let exact = term_text_len(&text);
            for cap in 0..=text.len() + 1 {
                assert_eq!(
                    term_text_len_up_to(&text, cap) <= cap,
                    exact <= cap,
                    "{text:?} capped at {cap}"
                );
            }
        }
    }
}

/// What `string_len`'s memo rests on: where a scan found no closing quote and stopped, no
/// quote of its kind before that offset closes one either (a quote there is one a backslash
/// escaped, and the scan from it is the same scan). Every text of up to eight bytes of
/// quotes, backslashes, line breaks and a letter, in a search and in an expression.
#[test]
fn a_failed_string_leaves_no_later_quote_before_it() {
    let alphabet = ['"', '\'', '\\', 'a', '\n'];
    let mut skipped = 0;
    for len in 1..=8_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            for in_search in [false, true] {
                for (at, quote) in source.match_indices(['"', '\'']) {
                    let mut miss = [(0, 0); 2];
                    let kind = usize::from(quote == "'");
                    string_reference(source.split_at(at).1, in_search, &mut miss, at);
                    let (from, to) = miss[kind];
                    if (from, to) == (0, 0) {
                        continue;
                    }
                    assert_eq!(from, at, "{source:?}");
                    for (later, _) in source
                        .match_indices(quote)
                        .filter(|&(l, _)| at < l && l < to)
                    {
                        skipped += 1;
                        assert!(
                            string_reference(
                                source.split_at(later).1,
                                in_search,
                                &mut [(0, 0); 2],
                                later
                            )
                            .is_none(),
                            "{source:?}: {at}, {later}"
                        );
                    }
                }
            }
        }
    }
    assert!(skipped > 1_000, "{skipped}");
}

/// The proved scan is the reference (the scan as it was, `string_reference`), alone and with the
/// memos kept across every quote of the text, as the driver keeps them. Every text of up to
/// eight bytes of quotes, backslashes, a line break and a letter, in a search and in an
/// expression.
#[test]
fn the_proved_string_scan_is_the_reference_with_and_without_its_memo() {
    // The second alphabet adds what can follow a closed string: a space, a stop byte,
    // white space of three bytes and a letter of two.
    let alphabets: [(&[char], u32); 2] = [
        (&['"', '\'', '\\', 'a', '\n'], 8),
        (&['"', '\'', '\\', 'a', '\n', ' ', '(', '\u{3000}', 'é'], 6),
    ];
    for (alphabet, longest) in alphabets {
        for len in 1..=longest {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for in_search in [false, true] {
                    let mut kept = QuoteMemo::new();
                    for (at, _) in source.match_indices(['"', '\'']) {
                        let reference = string_reference(
                            source.split_at(at).1,
                            in_search,
                            &mut [(0, 0); 2],
                            at,
                        );
                        let alone = string_len(&source, at, in_search, &mut QuoteMemo::new());
                        let with_memo = string_len(&source, at, in_search, &mut kept);
                        assert_eq!(alone, reference, "{source:?} at {at}");
                        assert_eq!(with_memo, reference, "{source:?} at {at}, with the memo");
                    }
                }
            }
        }
    }
}

/// What `compound_len`'s memo rests on: where a scan found no compound, no start between its
/// start and its first quoted part or escape finds one either. Every text of up to eight
/// bytes of quotes, backslashes, `=`, a space and a letter.
#[test]
fn no_compound_before_the_first_quoted_part_of_a_scan_that_found_none() {
    let alphabet = ['"', '\\', '=', ' ', 'a', 'é'];
    let mut skipped = 0;
    for len in 1..=7_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            let (found, _, clear) = compound_len(&source);
            if found.is_some() {
                continue;
            }
            for start in source
                .char_indices()
                .map(|(i, _)| i)
                .filter(|&i| 0 < i && i < clear)
            {
                skipped += 1;
                assert_eq!(
                    compound_len(source.split_at(start).1).0,
                    None,
                    "{source:?} at {start}"
                );
            }
        }
    }
    assert!(skipped > 1_000, "{skipped}");
}

/// The proved scanners are the scans as they were (`scan_tick`, `term_text_len_up_to`,
/// `callword_len`, `ident_len`, `template_len`, `prefix_field_len`, and logos's search
/// token through `search_lexed`), from every character of every text of up to four
/// characters of what each reads, the word and template scans alone and with the memo
/// kept across the text's characters, as the driver keeps it.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one exhaustive sweep, scanner by scanner"
)]
fn the_proved_scanners_are_the_reference() {
    let alphabet = [
        '`', '(', ')', '"', '\\', '\'', '|', '<', '>', '=', '+', '-', '*', '.', ':', 'a', 'B', '_',
        '1', ' ', '\u{3000}', 'é',
    ];
    let class = |c| if c { Class::Generic } else { Class::Search };
    for len in 1..=4_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            let mut kept_runs = [WordRun::new(); 64];
            let mut kept_template = NoTemplate::new();
            let mut kept_probe = RunMemo::new();
            let mut kept_prefix = RunMemo::new();
            let mut kept_call = RunMemo::new();
            let mut kept_tick = TickMemo::new();
            for (at, _) in source.char_indices() {
                let rest = source.split_at(at).1;
                let tick = scan_tick(rest).map(|(t, l)| (t == Tick::Comment, l));
                assert_eq!(
                    scan_tick_at(&source, at, &mut TickMemo::new()).map(|(c, e)| (c, e - at)),
                    tick,
                    "{source:?} at {at}"
                );
                assert_eq!(
                    scan_tick_at(&source, at, &mut kept_tick).map(|(c, e)| (c, e - at)),
                    tick,
                    "{source:?} at {at}, with the memo"
                );
                for cap in [0, 1, 2, usize::MAX] {
                    assert_eq!(
                        term_text_end(&source, at, cap, &mut PartMemo::new()) - at,
                        term_text_len_up_to(rest, cap),
                        "{source:?} at {at}, cap {cap}"
                    );
                }
                assert_eq!(
                    callword_end(&source, at, &mut RunMemo::new()).map(|e| e - at),
                    callword_len(rest),
                    "{source:?} at {at}"
                );
                assert_eq!(
                    callword_end(&source, at, &mut kept_call).map(|e| e - at),
                    callword_len(rest),
                    "{source:?} at {at}, with the memo"
                );
                assert_eq!(
                    ident_end(&source, at).map(|e| e - at),
                    ident_len(rest),
                    "{source:?} at {at}"
                );
                assert_eq!(
                    template_end(&source, at, &mut RunMemo::new())
                        .ok()
                        .map(|e| e - at),
                    template_len(rest),
                    "{source:?} at {at}"
                );
                assert_eq!(
                    template_at(&source, at, &mut kept_template, &mut kept_probe).map(|e| e - at),
                    template_len(rest),
                    "{source:?} at {at}, with the memo"
                );
                assert_eq!(
                    prefix_field_end(&source, at, &mut RunMemo::new()).map(|e| e - at),
                    prefix_field_len(rest),
                    "{source:?} at {at}"
                );
                assert_eq!(
                    prefix_field_end(&source, at, &mut kept_prefix).map(|e| e - at),
                    prefix_field_len(rest),
                    "{source:?} at {at}, with the memo"
                );
                // A start in a run of backslashes, on one or on the quote it
                // ends in, is one the lexer never makes: a word takes every
                // backslash it meets, and a pair of them (`\\`) is read from
                // the word's start, which `rest` has lost. The proved scan
                // reads them from the source's, as `stops_word` says.
                if at > 0
                    && source.as_bytes()[at - 1] == b'\\'
                    && matches!(source.as_bytes()[at], b'"' | b'\\')
                {
                    continue;
                }
                let mut lexer = Search::lexer(rest);
                let Some(Ok(token)) = lexer.next() else {
                    continue;
                };
                let (slice, end) = (lexer.slice(), lexer.span().end);
                for flags in 0..64_u32 {
                    let bit = |k: u32| flags >> k & 1 == 1;
                    let ctx = TokenContext {
                        class: class(bit(0)),
                        spelling: Spelling {
                            signs: bit(1),
                            call_words: bit(2),
                            narrow_words: bit(3),
                            ..Spelling::default()
                        },
                        after_operator: bit(4),
                    };
                    let flat = Ctx {
                        not_search: bit(0),
                        after_operator: bit(4),
                        after_equals: false,
                        at_start: bit(5),
                        signs: bit(1),
                        prefix_fields: false,
                        call_words: bit(2),
                        narrow_words: bit(3),
                    };
                    let reference = search_lexed(token, slice, end, ctx);
                    let proved = |run: &mut WordRun| {
                        if word_stops(source.as_bytes(), at) {
                            search_at(&source, at)
                                .map(|(t, l)| (search_kind_at(t, &source, at, at + l), l))
                        } else {
                            Some(word_token(&source, at, flat, run))
                        }
                    };
                    assert_eq!(
                        proved(&mut WordRun::new()),
                        Some(reference),
                        "{source:?} at {at}, flags {flags:b}"
                    );
                    assert_eq!(
                        proved(&mut kept_runs[flags as usize]),
                        Some(reference),
                        "{source:?} at {at}, flags {flags:b}, with the memo"
                    );
                }
            }
        }
    }
}

/// The template scan with its memos is the reference at every start of every short text
/// with markers in it: the sweep above is too short to hold one (`<<A>>` is five bytes).
/// A start inside a run the memo knows, at its end, past a marker and past a name that
/// opens none is answered from the memo or read once.
#[test]
fn the_template_memos_are_the_reference_across_markers() {
    let alphabet = ['<', '>', 'A', '1', '.', 'a', ' '];
    for len in 1..=8_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            let (mut template, mut probe) = (NoTemplate::new(), RunMemo::new());
            for (at, _) in source.char_indices() {
                assert_eq!(
                    template_at(&source, at, &mut template, &mut probe).map(|e| e - at),
                    template_len(source.split_at(at).1),
                    "{source:?} at {at}"
                );
            }
        }
    }
}

/// The tick scan with its memos is the scan as it was, at every start of every text over
/// the characters that make comments and macros (`` ` ``, `(`, `)`, a name, a space, `"`),
/// runs of backticks of every length up to the longest the text holds included.
#[test]
fn the_tick_scan_is_the_reference_with_and_without_its_memo() {
    let alphabet = ['`', '(', ')', 'a', ' ', '"'];
    for len in 1..=9_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            let mut kept = TickMemo::new();
            for (at, _) in source.match_indices('`') {
                let reference =
                    scan_tick(source.split_at(at).1).map(|(t, l)| (t == Tick::Comment, l));
                let alone = scan_tick_at(&source, at, &mut TickMemo::new());
                let with_memo = scan_tick_at(&source, at, &mut kept);
                assert_eq!(
                    alone.map(|(c, e)| (c, e - at)),
                    reference,
                    "{source:?} at {at}"
                );
                assert_eq!(
                    with_memo.map(|(c, e)| (c, e - at)),
                    reference,
                    "{source:?} at {at}, with the memo"
                );
            }
        }
    }
}

/// Backticks that start nothing are read once, not from each start: a comment that never
/// closes (the scan to the end of the text was repeated from each run of three), a macro
/// whose arguments never close (`` `a( `` repeated) and a name run with no backtick after.
#[test]
fn backticks_that_open_nothing_are_read_once() {
    for (head, unit, tail) in [
        ("", "``` a `` b ", ""),
        ("", "`a(", ""),
        ("", "`a(b", "`"),
        ("", "`a", ""),
        ("| eval x=", "`a(", ""),
        ("| eval x=", "```` ``", ""),
        ("| foreach ", "`a(x ", ""),
    ] {
        for repeats in [1_000_usize, 10_000, 20_000] {
            let source = format!("{head}{}{tail}", unit.repeat(repeats));
            let started = std::time::Instant::now();
            let lexemes = lex(&source);
            assert!(
                started.elapsed().as_secs() < 10,
                "{head}{unit:?} x {repeats}: {:?}",
                started.elapsed()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

/// The bytes `white_space_at` reads are `char::is_whitespace`'s (Unicode's `White_Space`)
/// for every `char`, alone and with a character after it.
#[test]
fn white_space_at_is_char_is_whitespace() {
    let mut buf = [0_u8; 8];
    for c in '\0'..=char::MAX {
        let n = c.encode_utf8(&mut buf).len();
        buf[n] = b'a';
        assert_eq!(is_white_space_at(&buf[..n], 0), c.is_whitespace(), "{c:?}");
        assert_eq!(is_white_space_at(&buf[..=n], 0), c.is_whitespace(), "{c:?}");
    }
}

/// The proved compound scan is the reference (`compound_len`, the scan as it was), alone
/// and with one memo kept across every start of the text, as the driver keeps it. Every
/// text of up to seven characters of quotes, backslashes, `=`, a space, a letter, `é`,
/// U+3000 and a line feed.
#[test]
fn the_proved_compound_scan_is_the_reference_with_and_without_its_memo() {
    let alphabet = ['"', '\\', '=', ' ', 'a', 'é', '\u{3000}', '\n'];
    for len in 1..=7_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            let mut kept = NoCompound::new();
            for (at, _) in source.char_indices() {
                let (reference, scanned, clear) = compound_len(source.split_at(at).1);
                let (found, end, first, reach) = compound_scan(&source, at);
                assert!(end <= reach && reach <= source.len(), "{source:?} at {at}");
                assert_eq!(
                    (found.then_some(end - at), end - at, first - at),
                    (reference, scanned, clear),
                    "{source:?} at {at}"
                );
                assert_eq!(
                    compound_at(&source, at, &mut NoCompound::new()).0,
                    reference,
                    "{source:?} at {at}"
                );
                assert_eq!(
                    compound_at(&source, at, &mut kept).0,
                    reference,
                    "{source:?} at {at}, with the memo"
                );
            }
        }
    }
}

/// `\"` repeated, then a backslash and a line feed: the scan from the first quote stops
/// at the line break, and so would the scan from each `\"` after it (a backslash before a
/// line break did not make the scan remember where it stopped: quadratic before #2639).
#[test]
fn a_string_cut_by_a_line_break_is_read_once() {
    for (head, quote) in [
        ("index=main x=", '"'),
        ("| eval x=if(a=", '"'),
        ("index=main x=", '\''),
    ] {
        for pairs in [1_000_usize, 10_000, 20_000] {
            let source = format!("{head}{quote}{}\\\n", format!("\\{quote}").repeat(pairs));
            STRING_READS.with(|n| n.set(0));
            let lexemes = lex(&source);
            let reads = STRING_READS.with(std::cell::Cell::get);
            assert!(
                reads <= 2 * source.len(),
                "{pairs}: {reads} reads, {} bytes",
                source.len()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

/// A command that takes names cuts a word at each quote in it
/// (`narrow_words`); any other command keeps the word whole.
#[test]
fn a_command_that_takes_names_cuts_a_word_at_its_quotes() {
    let cut = [
        (K::IDENT, "a"),
        (K::SEARCH_WORD_TOKEN, "'"),
        (K::IDENT, "b"),
        (K::SEARCH_WORD_TOKEN, "'"),
        (K::IDENT, "c"),
    ];
    for command in [
        "fields",
        "sort",
        "dedup",
        "rename",
        "inputlookup",
        "table",
        "rex",
        "fillnull",
        "mvexpand",
        "makemv",
        "join",
        "lookup",
        "outputlookup",
        "foreach",
        "spath",
        "tojson",
        "head",
        "tail",
    ] {
        let source = format!("| {command} a'b'c");
        assert_eq!(kinds(&source)[2..], cut, "{command}");
    }
    assert_eq!(kinds("| zzz a'b'c")[2..], [(K::SEARCH_WORD_TOKEN, "a'b'c")]);
}

/// A `'` string that a word continues (`'a\'a\'a'c`) is a word, which a command that takes
/// names stops at each quote (`narrow_words`): the next token starts at the escaped quote
/// inside, whose scan reads to the same closing quote and is a word again. Each was read
/// to the end (quadratic in the string) before #2639.
#[test]
fn a_continued_string_is_read_once() {
    for head in ["| fields ", "| table ", "index=main "] {
        for pairs in [1_000_usize, 10_000, 20_000] {
            let source = format!("{head}'{}a'c", "a\\'".repeat(pairs));
            STRING_READS.with(|n| n.set(0));
            let lexemes = lex(&source);
            let reads = STRING_READS.with(std::cell::Cell::get);
            assert!(
                reads <= 2 * source.len(),
                "{head}{pairs}: {reads} reads, {} bytes",
                source.len()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

/// The word scans of a token that stops inside a run of word characters are read once:
/// a word of a command that takes names stops at each `'` (`| fields 'a\'a\'…`), a word of
/// `fields` at each `+` (`a+a+…`), and an expression's number before a `.` (`1.1.1.…`),
/// whose `foreach` template scan reads the whole run. Each token read the rest of the run
/// again (quadratic in it) before #2639.
#[test]
fn a_word_cut_inside_its_run_is_read_once() {
    for (head, unit, tail) in [
        ("| fields '", "a\\'", "a'c"),
        ("| table '", "a\\'", "a'c"),
        ("| fields a", "+a", ""),
        ("| eval x=", "1.", "1"),
    ] {
        for pairs in [1_000_usize, 10_000, 20_000] {
            let source = format!("{head}{}{tail}", unit.repeat(pairs));
            let started = std::time::Instant::now();
            let lexemes = lex(&source);
            assert!(
                started.elapsed().as_secs() < 10,
                "{head}{pairs}: {:?}",
                started.elapsed()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

/// The guard on a compound scan's start (`search_token`: no backslash before it) never
/// refuses a scan the lexer made before it: the only difference between the lexer with and
/// without the guard is such a refusal, so none happening is the proof that the guard changes
/// no lexing. The refusals are counted (`count_compound_refusal`); every text of up to six
/// characters of the alphabets below, and long random texts of fragments, lex with none.
#[test]
fn the_guard_on_a_compound_start_never_refuses_a_scan() {
    let alphabets: [&[char]; 3] = [
        &['\\', '=', '"', '\'', ' ', '`', '|', 'a'],
        &['\\', '=', '"', '<', '!', '\n', '[', 'a'],
        &['\\', '=', '"', '\'', '\t', '`', '/', '*'],
    ];
    COMPOUND_REFUSALS.with(|n| n.set(0));
    for alphabet in alphabets {
        for len in 1..=6_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for head in [
                    "",
                    "| inputlookup x=",
                    "index=a b=",
                    "| eval y=if(c=",
                    "x=`c` ",
                ] {
                    let text = format!("{head}{source}");
                    let _ = lex(&text);
                    assert_eq!(COMPOUND_REFUSALS.with(std::cell::Cell::get), 0, "{text:?}");
                }
            }
        }
    }
    let fragments = [
        "\\",
        "=",
        "\"",
        "'",
        " ",
        "`c`",
        "``",
        "|",
        "a",
        "x=",
        "!=",
        ">=",
        "<",
        "\n",
        "\\\"",
        "\\\\",
        "\"b\"",
        "'b'",
        " /* ",
        "index=",
        "| eval ",
        "| where ",
        "| search ",
        "(",
        ")",
        ",",
        "é",
        "\u{3000}",
        "[",
        "]",
        "== ",
        "q\"",
    ];
    let mut state = 0x9E37_79B9_7F4A_7C15_u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..3_000 {
        let count = 1 + usize::try_from(next() % 400).unwrap_or(1);
        let text: String = (0..count)
            .map(|_| fragments[usize::try_from(next() % fragments.len() as u64).unwrap_or(0)])
            .collect();
        let _ = lex(&text);
        assert_eq!(COMPOUND_REFUSALS.with(std::cell::Cell::get), 0, "{text:?}");
    }
}

/// `a=` repeated, then a quoted part: no compound starts from the first `=`, and none
/// from any `=` after it before the quoted part, so the scan is not repeated (it was from
/// each `=`: quadratic before #2639).
/// The counter the bounds below hold counts the bytes the compound scans read, exactly: one
/// that counted nothing would pass every bound.
#[test]
fn a_compound_scan_counts_the_bytes_it_reads() {
    for (source, reads) in [
        ("| inputlookup x=a=\"b\"", 5),
        ("| inputlookup x=a=a=a=\"b\" ", 10),
        ("| inputlookup x='a\"b' z=q\" ", 14),
    ] {
        COMPOUND_READS.with(|n| n.set(0));
        let _ = lex(source);
        assert_eq!(COMPOUND_READS.with(std::cell::Cell::get), reads, "{source}");
    }
}

#[test]
fn a_compound_scan_that_ends_in_a_quoted_part_is_read_once() {
    for tail in ["\"b\"", "\"b\" "] {
        for pairs in [1_000_usize, 10_000, 20_000] {
            let source = format!("| inputlookup x={}{tail}", "a=".repeat(pairs));
            COMPOUND_READS.with(|n| n.set(0));
            let lexemes = lex(&source);
            let reads = COMPOUND_READS.with(std::cell::Cell::get);
            assert!(
                reads <= 2 * source.len(),
                "{pairs}: {reads} reads, {} bytes",
                source.len()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

/// A compound scan can start strictly inside a quoted unit that an earlier scan read, because a
/// string token of one quote kind can end inside a unit of the other (`x='a"b' z=q"`: the scan
/// from after `x=` reads `'a` and the unit `"b' z=q"`, the `'a"b'` string ends at the `"` unit's
/// body, and the `=` of `z=` starts a second scan inside it). The proof bounds those reads whatever
/// the shape (`lemma_compound_cost`: the guard on the start, `lemma_tail`); this holds the true
/// count, failed parts included, mirrored by `count_compound_reads`, to four bytes of the
/// source's on chains of those shapes as a runtime check of it: both
/// quote kinds ending inside units of the other, with escapes, with and without a closing
/// quote at the end, and each at 1 000, 10 000 and 20 000 repeats.
#[test]
fn compound_scans_started_inside_a_quoted_unit_are_read_a_constant_number_of_times() {
    for (head, unit, tail) in [
        ("| inputlookup ", "x='a\"b' z=q\" ", ""),
        ("| inputlookup ", "x='a\"b' z=q\"", ""),
        ("| inputlookup ", "x='a\"b' z=q\" ", "\""),
        ("| inputlookup ", "x='a\"b' z='c\"d' ", ""),
        ("| inputlookup ", "x='a\"b' z='c\"d' ", "'"),
        ("| inputlookup ", "x=\"a'b\" z=q' ", ""),
        ("| inputlookup ", "x=\"a'b\" z=\"c'd\" ", "\""),
        ("| inputlookup ", "x='a\\\"b' z=q\" ", ""),
        ("| inputlookup ", "x=a'b\\\"c' z=\"", ""),
        ("| inputlookup x=", "'a\"b' z=", ""),
        ("| inputlookup x=", "'a\"b' z=k=", "\""),
        ("| inputlookup x=", "'a\"b'=\"c'd\"=", "\""),
        ("| lookup x ", "'a\"b' z=q\" ", ""),
        ("| collect index=", "'a\"b' z=q\"", ""),
    ] {
        for repeats in [1_000_usize, 10_000, 20_000] {
            let source = format!("{head}{}{tail}", unit.repeat(repeats));
            COMPOUND_READS.with(|n| n.set(0));
            let started = std::time::Instant::now();
            let lexemes = lex(&source);
            let reads = COMPOUND_READS.with(std::cell::Cell::get);
            assert!(
                reads <= 4 * source.len(),
                "{head}{unit:?} x {repeats}: {reads} reads, {} bytes",
                source.len()
            );
            assert!(
                started.elapsed().as_secs() < 10,
                "{head}{unit:?} x {repeats}: {:?}",
                started.elapsed()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

#[test]
fn scans_read_multi_byte_text() {
    assert_eq!(callword_len("now()😀"), Some(5));
    assert_eq!(callword_len("é()"), None);
    assert_eq!(term_text_len("é😀 x"), "é😀".len());
    assert_eq!(term_text_len("é\"😀 )\"😀) x"), "é\"😀 )\"😀".len());
    assert_eq!(term_text_len("😀|x"), "😀".len());
    assert_eq!(
        compound_len("a=\"é\"😀\\é x"),
        (Some("a=\"é\"😀\\é".len()), "a=\"é\"😀\\é".len(), 2)
    );
    assert_eq!(compound_len("é😀 x"), (None, "é😀".len(), "é😀".len()));
    // A quoted part last: no compound, and no start before it makes one.
    assert_eq!(
        compound_len("é=a\"b\" x"),
        (None, "é=a\"b\"".len(), "é=a".len())
    );
    assert_eq!(after_first("😀é"), "é");
    assert_eq!(after_first(""), "");
    // A word cut at its quote, and at a `+` after its first character.
    let source = "| rename é😀'x' as y | fields + \u{70f}+é";
    let text: String = kinds(source).iter().map(|(_, text)| *text).collect();
    assert_eq!(text, source.replace(' ', ""));
}

/// The lexemes of every short text with backticks in it, behind each mode that reads them
/// differently (a search, an expression, a directive's raw text, a nested search, a list,
/// an open string), are the lexemes the lexer gave when logos read backticks through its
/// own callback, before `tick_token` took them over (#2735): a hash of every lexeme's kind
/// and range, FNV-1a over 449 000 texts. It was computed with the lexer of the commit
/// before that change (`fe7f290fc`, #2734); a change that reads backticks in another
/// order, after `template_at` or `compound_at` say, changes it. A deliberate change of
/// what the lexer returns is the only reason to compute it again.
#[test]
fn backticks_lex_as_they_did_when_logos_read_them() {
    const EXPECTED: u64 = 0x67be_c909_99ff_4197;
    const PREFIXES: [&str; 12] = [
        "",
        "| eval x=",
        "| where ",
        "| foreach f [eval y=",
        "| fields ",
        "x TERM(",
        "| stats count(",
        "| rex field=a ",
        "| tstats count where ",
        "| eval x=\"",
        "`m( ",
        "``` ",
    ];
    let alphabet = ['`', '(', ')', 'a', ' ', '"', '|', 'é'];
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    let mut feed = |value: u64| {
        for byte in value.to_le_bytes() {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for len in 1..=5_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            for prefix in PREFIXES {
                for lexeme in lex(&format!("{prefix}{source}")) {
                    feed(u64::from(lexeme.kind.0));
                    feed(u64::from(u32::from(lexeme.range.start())));
                    feed(u64::from(u32::from(lexeme.range.end())));
                }
                feed(u64::MAX);
            }
        }
    }
    assert_eq!(hash, EXPECTED, "{hash:#x}");
}

/// The part memo is sound: one memo carried across the increasing starts of a text gives each
/// start the text the reference scan gives. The scan over every short text elsewhere uses a
/// fresh memo for each call, so only the whole-lexer tests would reach a hit; here the shapes
/// that make one (a part that never closes, `\"` after it, a line break after a backslash) are
/// every text of up to six characters, and a few long ones repeated.
#[test]
fn the_part_memo_carried_across_starts_gives_the_reference_text() {
    let alphabet = ['\\', '"', 'a', ' ', ')', '\n'];
    let mut sources: Vec<String> = Vec::new();
    for len in 1..=6_u32 {
        for n in 0..alphabet.len().pow(len) {
            sources.push(
                (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect(),
            );
        }
    }
    for unit in [
        "TERM(\\\"a ",
        "CASE(x\\\"a ",
        "\"a\\\n",
        "\\\"\\\"a\\\" ",
        "(a\"b\\\"c ",
    ] {
        sources.push(unit.repeat(8));
        sources.push(format!("{}\"x", unit.repeat(5)));
    }
    for source in &sources {
        let mut part = PartMemo::new();
        for (at, _) in source.char_indices() {
            assert_eq!(
                term_text_end(source, at, usize::MAX, &mut part) - at,
                term_text_len_up_to(source.split_at(at).1, usize::MAX),
                "{source:?} at {at}, with the memo"
            );
        }
    }
}

/// A quoted part of a directive's raw text that does not close is read to where it stops, once:
/// outside a quote a backslash is an ordinary character, so in `TERM(\"a ` the text is `\`, the
/// `"` opens a part that no later quote closes (each is `\"`), and every later directive of the
/// same shape starts inside that tail (it was read again from each: quadratic, 1.8 billion reads
/// for 20 000 directives). The part memo makes the failure known to every `"` the scan stepped
/// over. The test-only `TERM_TAIL_READS` (a runtime guard that duplicates the proved count) counts the bytes the scans read, and this holds it to
/// four to a byte of the source on directives repeated whose part is escaped to the end of the
/// text, cut by a line break after a backslash, or closes.
#[test]
fn an_unclosed_quoted_part_in_raw_text_is_read_once() {
    for (head, unit, tail) in [
        ("", "TERM(\"a\\\n", ""),
        ("", "TERM(\"\\\" ", ""),
        ("", "TERM(\\\"a ", "\"x"),
        ("", "TERM(\\\"a ", ""),
        ("", "CASE(x\\\"a ", ""),
        ("| search ", "TERM(\\\"a ", ""),
        ("| where a=", "TERM(\\\"a ", ""),
        ("", "TERM(\\\"\\\"a\\\" ", ""),
        ("", "TERM(a\"", ""),
        ("", "TERM(\"b TERM(\\\"b ", ""),
        ("| search ", "CASE(\"x\\\n", ""),
    ] {
        for repeats in [1_000_usize, 10_000, 20_000] {
            let source = format!("{head}{}{tail}", unit.repeat(repeats));
            TERM_TAIL_READS.with(|n| n.set(0));
            let started = std::time::Instant::now();
            let lexemes = lex(&source);
            let reads = TERM_TAIL_READS.with(std::cell::Cell::get);
            assert!(
                reads <= 4 * source.len(),
                "{unit:?} x {repeats}: {reads} reads, {} bytes",
                source.len()
            );
            assert!(
                started.elapsed().as_secs() < 10,
                "{unit:?} x {repeats}: {:?}",
                started.elapsed()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

/// The part that does not close is counted from its `"` to the byte its scan stopped at: the
/// end of the text, or the backslash with nothing after it to escape, which is read too.
#[test]
fn an_unclosed_quoted_part_counts_the_bytes_it_reads() {
    for (source, expected) in [
        ("TERM(\"ab", 3),
        ("TERM(\"ab\\", 4),
        ("TERM(\"ab\\\n", 4),
        ("TERM(\"ab\")", 0),
    ] {
        TERM_TAIL_READS.with(|n| n.set(0));
        lex(source);
        assert_eq!(
            TERM_TAIL_READS.with(std::cell::Cell::get),
            expected,
            "{source:?}"
        );
    }
}

/// The dynamic name and token name scans (`dynamic_end`, `token_name_end`) read each byte of a
/// run a constant number of times, whatever shape of text would make them read a run again
/// from many starts if they did (#2748). The proof bounds the bytes they read at seven and
/// four to a byte of the source (`lemma_reads_total`); `NAME_READS` mirrors what the proof
/// counts, and holds it to four on the shapes that read a long run from many starts if any
/// does: a run after a `{` or a `$` that is a thousand units long (`long`: the counter must see
/// most of it, so that the shape is not vacuous), and the same with the closing `}` or `$`
/// that makes the run the token. With the dynamic name memo off (`dynamic_end` never answering
/// from it) the count on `a{` repeated a thousand times is 9008 for 2011 bytes, and this fails.
#[test]
fn the_name_runs_the_scans_read_are_read_a_constant_number_of_times() {
    for (head, unit, tail, long) in [
        ("", "1.", "1", false),
        ("", "a.", "a", false),
        ("", "a:", "a", false),
        ("", "${", "", false),
        ("", "a{", "", false),
        ("", "a{b.", "", false),
        ("", "a{b.", "}", false),
        ("", "$a.b", "", false),
        ("", "$a:b.", "$", false),
        ("", "1a", "", false),
        ("", "a_", "a", false),
        ("", "$", "", false),
        ("a{", "b.", "", true),
        ("a{", "b.", "}", false),
        ("{", "b.", "", true),
        ("a{", "_1", "", true),
        ("$", "a.", "", true),
        ("$", "a.", "$", false),
        ("$a", ":a", "", true),
        ("1", "a", "{b.c", true),
    ] {
        for repeats in [1_000_usize, 10_000, 20_000] {
            let source = format!("| eval x=f({head}{}{tail}", unit.repeat(repeats));
            NAME_READS.with(|n| n.set(0));
            let started = std::time::Instant::now();
            let lexemes = lex(&source);
            let reads = NAME_READS.with(std::cell::Cell::get);
            assert!(
                reads <= 4 * source.len(),
                "{head}{unit:?} x {repeats}: {reads} reads, {} bytes",
                source.len()
            );
            assert!(
                !long || reads >= repeats,
                "{head}{unit:?} x {repeats}: {reads} reads, the run is not read"
            );
            assert!(
                started.elapsed().as_secs() < 10,
                "{head}{unit:?} x {repeats}: {:?}",
                started.elapsed()
            );
            assert_eq!(
                lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                source.len()
            );
        }
    }
}

/// What `expr_kind` made of a token before `Dynamic` and `TokenName` moved out of `Expr`.
fn kind_before(token: ExprAsBefore) -> K {
    match token {
        ExprAsBefore::Dynamic => K::DYNAMIC_NAME,
        ExprAsBefore::TokenName => K::TOKEN_NAME,
        ExprAsBefore::Whitespace => K::WHITESPACE,
        ExprAsBefore::Ident => K::IDENT,
        ExprAsBefore::Number => K::NUMBER_TOKEN,
        ExprAsBefore::Pipe => K::PIPE,
        ExprAsBefore::LBracket => K::L_BRACKET,
        ExprAsBefore::RBracket => K::R_BRACKET,
        ExprAsBefore::LParen => K::L_PAREN,
        ExprAsBefore::RParen => K::R_PAREN,
        ExprAsBefore::Comma => K::COMMA,
        ExprAsBefore::Eq => K::EQ,
        ExprAsBefore::Eq2 => K::EQ2,
        ExprAsBefore::Ne => K::NE,
        ExprAsBefore::Lt => K::LT,
        ExprAsBefore::Gt => K::GT,
        ExprAsBefore::Le => K::LE,
        ExprAsBefore::Ge => K::GE,
        ExprAsBefore::Bang => K::BANG,
        ExprAsBefore::Plus => K::PLUS,
        ExprAsBefore::Minus => K::MINUS,
        ExprAsBefore::Star => K::STAR,
        ExprAsBefore::Slash => K::SLASH,
        ExprAsBefore::Percent => K::PERCENT,
        ExprAsBefore::Dot => K::DOT,
    }
}

/// The expression token logos read at `pos` before #2748: its kind and length.
fn expr_before(source: &str, pos: usize) -> Option<(K, usize)> {
    let mut lexer = ExprAsBefore::lexer(source.get(pos..).unwrap_or(""));
    match lexer.next() {
        Some(Ok(token)) => Some((kind_before(token), lexer.span().end)),
        _ => None,
    }
}

/// The expression token at every start of `source`, as the driver reads it now: the proved
/// scans (`expr_found`), through the memos of the starts before it, which are every start in
/// turn, not only the starts of tokens, so that the memos answer for starts the lexer does not
/// make. It is the token logos read at that start before the two moved out of it, or its
/// absence.
fn check_expr_found_against_before(source: &str) {
    let mut names = Names::new();
    for pos in 0..source.len() {
        if !source.is_char_boundary(pos) {
            continue;
        }
        let found = expr_found(source, pos, &mut names);
        assert_eq!(found, expr_before(source, pos), "{source:?} at {pos}");
    }
}

/// `expr_found` is the longest match of the `Expr` that logos read before `Dynamic` and
/// `TokenName` moved out of it (#2748), at every start of every text of up to six characters
/// of the alphabet that makes or breaks a name token, then of long random texts, and of the
/// hostile shapes of the read-count test, through the memos.
#[test]
fn the_name_scans_and_the_reduced_expr_are_the_expr_logos_read_before() {
    let alphabet = ['a', '1', '_', '.', ':', '{', '}', '$', '(', '=', ' '];
    for len in 1..=6_u32 {
        for n in 0..alphabet.len().pow(len) {
            let mut source = String::new();
            for i in 0..len {
                source.push(alphabet[n / alphabet.len().pow(i) % alphabet.len()]);
            }
            check_expr_found_against_before(&source);
        }
    }
    let pieces = [
        "a", "ab", "b1", "_", "1", "12", ".", ":", "{", "}", "{a}", "{a.b}", "$", "$a$", "$a.b:c$",
        "$a", "(", ")", "=", " ", "x{y}z", "1{a}", "{1}", "1.5", "\u{e9}", "{\u{e9}}",
    ];
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..3_000 {
        let mut source = String::new();
        for _ in 0..(20 + next() % 180) {
            source.push_str(pieces[usize::try_from(next()).unwrap_or(0) % pieces.len()]);
        }
        check_expr_found_against_before(&source);
    }
    for (head, unit, tail, _long) in [
        ("", "1.", "1", false),
        ("", "a.", "a", false),
        ("", "a:", "a", false),
        ("", "${", "", false),
        ("", "a{", "", false),
        ("", "a{b.", "", false),
        ("", "a{b.", "}", false),
        ("", "$a.b", "", false),
        ("", "$a:b.", "$", false),
        ("", "1a", "", false),
        ("", "a_", "a", false),
        ("", "$", "", false),
        ("a{", "b.", "", true),
        ("a{", "b.", "}", false),
        ("{", "b.", "", true),
        ("a{", "_1", "", true),
        ("$", "a.", "", true),
        ("$", "a.", "$", false),
        ("$a", ":a", "", true),
        ("1", "a", "{b.c", true),
    ] {
        for repeats in [50_usize, 200] {
            let source = format!("{head}{}{tail}", unit.repeat(repeats));
            check_expr_found_against_before(&source);
        }
    }
}

/// The expression lexer's name tokens (`a{b}c`, `$name$`) and the tokens around them lex as
/// they did when logos read them (#2748): a hash of every lexeme's kind and range, FNV-1a,
/// over every text of up to six characters of the alphabet that makes or breaks one (a name
/// character, a digit, `_`, `.`, `:`, `{`, `}`, `$`, `(`, `=`, a space) behind a prefix that
/// opens an expression. It was computed with the lexer of the commit before the two moved out
/// of logos (`f915c0077`); a deliberate change of what the lexer returns is the only reason to
/// compute it again.
#[test]
fn name_tokens_lex_as_they_did_when_logos_read_them() {
    const EXPECTED: [u64; 2] = [0xb494_89b3_ea2a_dd29, 0x559d_d74f_1270_4582];
    const PREFIXES: [(&str, u32); 2] = [("| eval x=f(", 6), ("| where ", 5)];
    let alphabet = ['a', '1', '_', '.', ':', '{', '}', '$', '(', '=', ' '];
    let mut got = [0_u64; 2];
    for (index, (prefix, longest)) in PREFIXES.into_iter().enumerate() {
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        let mut feed = |value: u64| {
            for byte in value.to_le_bytes() {
                hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
            }
        };
        for len in 1..=longest {
            for n in 0..alphabet.len().pow(len) {
                let mut source = String::from(prefix);
                for i in 0..len {
                    source.push(alphabet[n / alphabet.len().pow(i) % alphabet.len()]);
                }
                for lexeme in lex(&source) {
                    feed(u64::from(lexeme.kind.0));
                    feed(u64::from(u32::from(lexeme.range.start())));
                    feed(u64::from(u32::from(lexeme.range.end())));
                }
                feed(u64::MAX);
            }
        }
        got[index] = hash;
    }
    assert_eq!(got, EXPECTED, "{got:#x?}");
}

/// The same as `name_tokens_lex_as_they_did_when_logos_read_them`, over long random texts:
/// names, dots, braces and dollar signs in runs, so that a name token, a failed one and a
/// number cut short of one follow each other (a xorshift generator with a fixed seed).
#[test]
fn long_random_texts_lex_as_they_did_when_logos_read_the_name_tokens() {
    const EXPECTED: u64 = 0xbdc6_2823_b7d0_a717;
    let pieces = [
        "a", "ab", "b1", "_", "1", "12", ".", ":", "{", "}", "{a}", "{a.b}", "$", "$a$", "$a.b:c$",
        "$a", "(", ")", "=", " ", ",", "x{y}z", "1{a}", "\"", "|", "\u{e9}",
    ];
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    let mut feed = |value: u64| {
        for byte in value.to_le_bytes() {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for round in 0..4_000_usize {
        let mut source = String::from(if round % 2 == 0 {
            "| eval x=f("
        } else {
            "| where "
        });
        let count = 20 + usize::try_from(next() % 180).unwrap_or(0);
        for _ in 0..count {
            let piece = pieces[usize::try_from(next()).unwrap_or(0) % pieces.len()];
            source.push_str(piece);
        }
        for lexeme in lex(&source) {
            feed(u64::from(lexeme.kind.0));
            feed(u64::from(u32::from(lexeme.range.start())));
            feed(u64::from(u32::from(lexeme.range.end())));
        }
        feed(u64::MAX);
    }
    assert_eq!(hash, EXPECTED, "{hash:#x}");
}

/// The lexemes of every short text behind each directive that takes raw text (`TERM(`,
/// `CASE(`, in a search, after `where`, after `=`), over the characters that end the text,
/// start a quoted part, a call word, a comment or a macro, are the lexemes the lexer gave
/// when it read the raw text before looking for a call word and decided a macro's
/// win with a capped scan of the text (#2737): a hash of every lexeme's kind and range,
/// FNV-1a. It was computed with the lexer of the commit before that change (`7a6b4eecf`);
/// a change of the order of the raw-text checks changes it, and a deliberate change of what
/// the lexer returns is the only reason to compute it again. It was computed again for
/// #4030, which keeps a `"` a backslash escapes in its search word: every lexeme that
/// changed is of a text with a backslash before a quote, which a diff of the lexemes of
/// every text of the sweep, old lexer against new, showed (46,213 of 2,171,617 changed).
#[test]
fn raw_text_lexes_as_it_did_before_the_call_word_check_moved() {
    const EXPECTED: u64 = 0x216f_ff09_7960_c949;
    const PREFIXES: [&str; 8] = [
        "TERM(",
        "CASE(",
        "x TERM(",
        "| search CASE(",
        "| where a=TERM(",
        "TERM( ",
        "| stats count(",
        "TERM(`m(1)` ",
    ];
    let alphabet = ['`', '(', ')', 'a', '_', ' ', '"', '|', '\\', '[', ']', '\n'];
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    let mut feed = |value: u64| {
        for byte in value.to_le_bytes() {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for len in 1..=5_u32 {
        for n in 0..alphabet.len().pow(len) {
            let source: String = (0..len)
                .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                .collect();
            for prefix in PREFIXES {
                for lexeme in lex(&format!("{prefix}{source}")) {
                    feed(u64::from(lexeme.kind.0));
                    feed(u64::from(u32::from(lexeme.range.start())));
                    feed(u64::from(u32::from(lexeme.range.end())));
                }
                feed(u64::MAX);
            }
        }
    }
    assert_eq!(hash, EXPECTED, "{hash:#x}");
}
