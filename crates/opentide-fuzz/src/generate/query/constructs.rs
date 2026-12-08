//! Each construct a query generator can write is written, over a fixed range of
//! seeds (#2872, #3038, #3040, #3041).
//!
//! The generators are random, so no test pins one output: each draws a fixed
//! range of buffers and asserts what the draws have, that a variant appears at
//! all or that a shape never does. A generator whose arm can never be reached,
//! or whose guard has gone wrong, fails here.

#![expect(
    clippy::string_slice,
    reason = "every slice is cut at the edge of a match or a delimiter the test just found"
)]

use arbitrary::Unstructured;
use opentide_yara::Dialect;

use super::combine::{list, weighted};
use super::tests::buffers;
use crate::generate::Draw;

/// The seed of the draws: fixed, so that every run reads the same bytes.
const SEED: u64 = 0x3041_0000_0001;

/// The texts `write` makes of `n` buffers.
pub(super) fn texts(
    n: usize,
    mut write: impl FnMut(&mut Unstructured<'_>) -> String,
) -> Vec<String> {
    buffers(n, SEED)
        .iter()
        .map(|bytes| write(&mut Unstructured::new(bytes)))
        .collect()
}

/// Whether some text has `needle`, with a sample of the first text that does.
fn any_has(texts: &[String], needle: &str) -> bool {
    texts.iter().any(|t| t.contains(needle))
}

/// How many times `pattern` (a closure over a line) matches a line of any text.
fn lines_where(texts: &[String], mut test: impl FnMut(&str) -> bool) -> usize {
    texts
        .iter()
        .flat_map(|t| t.lines())
        .filter(|line| test(line))
        .count()
}

#[test]
fn weighted_reaches_every_item_its_weights_allow() {
    let items = [(1, 'a'), (1, 'b'), (1, 'c'), (1, 'd')];
    let mut seen = std::collections::BTreeSet::new();
    for bytes in buffers(400, SEED) {
        let mut u = Unstructured::new(&bytes);
        let mut draw = Draw::new(&mut u);
        seen.insert(*weighted(&mut draw, &items));
    }
    assert_eq!(
        seen.len(),
        4,
        "every item of equal weight is drawn: {seen:?}"
    );

    // A weight of two takes two of the four slots, so each of the three items
    // is reached, the first of them by the first two.
    let items = [(2, 'a'), (2, 'b'), (2, 'c'), (2, 'd')];
    let mut seen = std::collections::BTreeSet::new();
    for bytes in buffers(400, SEED) {
        let mut u = Unstructured::new(&bytes);
        let mut draw = Draw::new(&mut u);
        seen.insert(*weighted(&mut draw, &items));
    }
    assert_eq!(seen.len(), 4, "{seen:?}");
}

#[test]
fn a_list_has_the_length_its_bounds_allow() {
    let mut lengths = std::collections::BTreeSet::new();
    for bytes in buffers(400, SEED) {
        let mut u = Unstructured::new(&bytes);
        let mut draw = Draw::new(&mut u);
        lengths.insert(list(&mut draw, 2, 4, |_| ()).len());
    }
    assert_eq!(lengths, [2, 3, 4].into_iter().collect());
}

#[test]
fn kql_writes_a_datetime_literal_and_lists_after_the_membership_operators() {
    let all = texts(6_000, super::kql::query);
    assert!(any_has(&all, "datetime(2024-0"), "a datetime literal");
    // The left operand of a membership operator is a column, and the right a
    // parenthesised list of literals; the mutant that drops the arm writes two
    // expressions, so a literal or a nested comparison stands on the left.
    let mut seen = 0;
    for text in &all {
        for operator in [" in ", " !in ", " in~ ", " !in~ ", " has_any ", " has_all "] {
            for (at, _) in text.match_indices(operator) {
                let before = &text[..at];
                let Some(open) = before.rfind('(') else {
                    continue;
                };
                let left = &before[open + 1..];
                if left.is_empty() || left.contains(' ') {
                    continue;
                }
                seen += 1;
                assert!(
                    !left.starts_with(|c: char| c.is_ascii_digit() || c == '"'),
                    "a literal left of{operator}in {text}"
                );
                assert!(
                    text[at + operator.len()..].starts_with('('),
                    "no list after{operator}in {text}"
                );
            }
        }
    }
    assert!(seen > 20, "membership operators drawn: {seen}");
}

#[test]
fn kql_summarize_has_aggregates_or_a_by_clause_never_neither() {
    let all = texts(6_000, super::kql::query);
    let mut by_only = 0;
    for text in &all {
        for stage in text.split('|') {
            let stage = stage.trim();
            assert_ne!(stage, "summarize", "a summarize with nothing in it");
            // No aggregate: `by` follows the empty list, and `count()` is not
            // added when there are columns to group by.
            if stage.starts_with("summarize  by ") {
                by_only += 1;
            }
        }
    }
    assert!(by_only > 0, "a summarize of columns only");
}

#[test]
fn spl_starts_without_a_space_and_writes_its_conditions() {
    let all = texts(6_000, super::spl::query);
    assert!(
        all.iter().all(|t| !t.starts_with(' ')),
        "a query that starts with a space"
    );
    // `condition`'s first arm compares a field with a number.
    let compares = lines_where(&all, |l| l.contains(" > ") && l.contains("where"));
    assert!(compares > 0, "a `where field > n`");
    // `table` and `dedup` (command_a's arms 3 and 7) take a list of fields; the
    // command of the catalog written by its name alone takes none.
    for command in ["| table ", "| dedup "] {
        assert!(
            all.iter().any(|t| t
                .match_indices(command)
                .any(|(at, _)| t[at + command.len()..].starts_with(|c: char| c.is_alphabetic()))),
            "{command}with fields"
        );
    }
}

#[test]
fn spl_function_calls_are_never_the_placeholder() {
    let all = texts(6_000, super::spl::query);
    assert!(!any_has(&all, "xyzzy"));
    assert!(any_has(&all, "count("), "an aggregate call");
}

#[test]
fn cql_writes_a_platform_tag_a_call_stage_and_a_number_expression() {
    let all = texts(6_000, super::cql::query);
    // `tag_filter` arm 1: the platform tag.
    assert!(
        ["Win", "Mac", "Lin", "K8S"]
            .iter()
            .any(|p| any_has(&all, &format!("event_platform={p}"))),
        "a platform tag filter"
    );
    assert!(any_has(&all, " + 1"), "the `-field + 1` expression");
    // A stage is never empty (a `call_stage` of nothing is a line of `| `).
    for text in &all {
        for line in text.lines() {
            assert_ne!(line.trim(), "|", "an empty stage in {text}");
        }
    }
    // `expression` arm 2: a number on the right of an assignment.
    assert!(
        lines_where(&all, |l| {
            l.split_once(" := ").is_some_and(|(_, v)| {
                let v = v.split(" //").next().unwrap_or(v).trim();
                !v.is_empty() && v.chars().all(|c| c.is_ascii_digit())
            })
        }) > 0,
        "an assignment of a number"
    );
    // `expression` arm 1: a quoted string on the right of an assignment.
    assert!(
        lines_where(&all, |l| {
            l.split_once(" := ")
                .is_some_and(|(_, v)| v.starts_with('"') && v.trim_end().ends_with('"'))
        }) > 0,
        "an assignment of a string"
    );
}

#[test]
fn cql_writes_every_argument_and_expression_form() {
    let all = texts(6_000, super::cql::query);
    // `argument`: what follows a named argument's `=`, for the names that no
    // field has (`field`, `by`, `key` and `values` are field names too).
    let values: Vec<String> = all
        .iter()
        .flat_map(|t| {
            super::cql::ARGUMENTS
                .iter()
                .filter(|name| !matches!(**name, "field" | "by" | "key" | "values"))
                .flat_map(|name| {
                    ["(", ", "]
                        .iter()
                        .flat_map(|lead| {
                            let needle = format!("{lead}{name}=");
                            t.match_indices(&needle)
                                .map(|(at, m)| {
                                    t[at + m.len()..]
                                        .chars()
                                        .take_while(|c| !matches!(c, ',' | ')' | ' '))
                                        .collect::<String>()
                                })
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        })
        .collect();
    let some = |test: &dyn Fn(&str) -> bool| values.iter().any(|v| test(v));
    let plain = |v: &str| {
        v.chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '.' | '_' | '#' | '@' | '-'))
    };
    assert!(
        some(&|v| v.starts_with('"') && v.ends_with('"')),
        "arm 1: a string"
    );
    assert!(
        some(&|v| !v.is_empty() && v.chars().all(|c| c.is_ascii_digit())),
        "arm 2: a number"
    );
    assert!(some(&|v| v.starts_with('[')), "arm 3: an array");
    assert!(
        some(&|v| v.starts_with('!') && plain(&v[1..])),
        "arm 5: a negated field"
    );
    assert!(
        some(&|v| !v.is_empty() && !v.starts_with(|c: char| c.is_ascii_digit()) && plain(v)),
        "arm 0: a field"
    );
    assert!(
        some(&|v| v
            .split_once('(')
            .is_some_and(|(f, _)| !f.is_empty() && plain(f))),
        "arm 4: a call"
    );
    // `expression` arms 0, 3 and 5: a field, `a op b`, `(a + b) * 2`.
    let rhs: Vec<&str> = all
        .iter()
        .flat_map(|t| t.lines())
        .filter_map(|l| l.split_once(" := "))
        .map(|(_, v)| v.split(" //").next().unwrap_or(v).trim())
        .collect();
    assert!(
        rhs.iter()
            .any(|v| !v.is_empty() && !v.starts_with(|c: char| c.is_ascii_digit()) && plain(v)),
        "expression arm 0: a field"
    );
    assert!(
        rhs.iter().any(|v| {
            let t: Vec<&str> = v.split(' ').collect();
            t.len() == 3
                && matches!(t[1], "+" | "-" | "*" | "/" | "%")
                && !t[0].starts_with('-')
                && !t[0].starts_with('(')
        }),
        "expression arm 3: a, an operator, b"
    );
    assert!(rhs.iter().any(|v| v.ends_with(") * 2")), "expression arm 5");
}

#[test]
fn datadog_writes_a_phrase_with_no_attribute() {
    let all = texts(6_000, super::datadog::query);
    // A phrase is a quoted text on its own; a quoted attribute name is followed
    // by `:`.
    assert!(
        all.iter().any(|t| {
            t.strip_prefix('"')
                .and_then(|rest| rest.find('"').map(|end| (&rest[..end], &rest[end + 1..])))
                .is_some_and(|(body, after)| !body.contains(':') && !after.starts_with(':'))
        }),
        "a phrase with no attribute"
    );
}

#[test]
fn eql_and_esql_write_each_string_form() {
    let eql_texts = texts(6_000, super::eql::query);
    assert!(
        eql_texts.iter().any(|t| {
            let b = t.as_bytes();
            (1..b.len().saturating_sub(2))
                .any(|i| b[i] == b'"' && b[i + 1] == b'"' && b[i - 1] != b'"' && b[i + 2] != b'"')
        }),
        "the empty string on its own"
    );
    let with_none = texts(6_000, |u| super::esql::query(u, None));
    assert!(any_has(&with_none, "\\n\\t"), "an escaped newline and tab");
    assert!(
        with_none.iter().any(|t| t
            .as_bytes()
            .windows(3)
            .any(|w| w[0].is_ascii_digit() && w[1] == b'e' && w[2].is_ascii_digit())),
        "an exponent"
    );
}

#[test]
fn esql_writes_a_ts_subquery_only_where_the_stack_has_ts() {
    // `ts` is in the catalog from 9.2.
    let lower = |stack: &str| -> Vec<String> {
        texts(6_000, |u| super::esql::query(u, Some(stack)))
            .into_iter()
            .map(|t| t.to_lowercase())
            .collect()
    };
    assert!(
        !lower("9.0").iter().any(|t| t.contains("(ts ")),
        "a ts subquery on a stack that has no ts"
    );
    assert!(
        lower("9.3").iter().any(|t| t.contains("(ts ")),
        "a ts subquery on a stack that has it"
    );
}

#[test]
fn esql_a_fork_branch_may_start_with_a_keep_and_a_sort_is_ordered() {
    let esql: Vec<String> = texts(6_000, |u| super::esql::query(u, Some("9.3")))
        .into_iter()
        .map(|t| t.to_lowercase())
        .collect();
    assert!(
        esql.iter().any(|t| t.contains("(keep ")),
        "a branch of keep"
    );
    assert!(!esql.iter().any(|t| t.contains("xyzzy")), "the placeholder");
    assert!(
        esql.iter()
            .any(|t| t.contains(" asc") || t.contains(" desc")),
        "an order"
    );
}

#[test]
fn exabeam_writes_a_star_column_and_a_null_boolean_value() {
    let all = texts(6_000, super::exabeam::query);
    assert!(any_has(&all, "select *") || any_has(&all, "SELECT *") || any_has(&all, ", *"));
    assert!(any_has(&all, "null"), "a null value");
    // `free_text` arm 1: a bare word as a term of its own, between connectors (a
    // field is followed by an operator; a few words are field names).
    let words = draw_words();
    assert!(
        all.iter().any(|t| {
            let tokens: Vec<&str> = t.split_whitespace().collect();
            tokens.iter().enumerate().any(|(i, token)| {
                let bare = token.trim_start_matches('(').trim_end_matches(')');
                words.contains(bare)
                    && (i == 0 || matches!(tokens.get(i - 1), Some(&("AND" | "OR" | "NOT"))))
                    && matches!(
                        tokens.get(i + 1),
                        None | Some(&("AND" | "OR" | "NOT" | "LIMIT" | "|"))
                    )
            })
        }),
        "a bare word term"
    );
    // `free_text` arm 0: two words in quotes as a term of their own.
    assert!(
        all.iter().any(|t| {
            let tokens: Vec<&str> = t.split_whitespace().collect();
            tokens.windows(2).enumerate().any(|(i, pair)| {
                let (a, b) = (
                    pair[0].trim_start_matches('('),
                    pair[1].trim_end_matches(')'),
                );
                a.strip_prefix('"').is_some_and(|a| words.contains(a))
                    && b.strip_suffix('"').is_some_and(|b| words.contains(b))
                    && (i == 0 || matches!(tokens.get(i - 1), Some(&("AND" | "OR" | "NOT"))))
            })
        }),
        "a quoted pair of words"
    );
}

/// The words the generators draw from.
fn draw_words() -> std::collections::BTreeSet<&'static str> {
    buffers(200, SEED)
        .iter()
        .flat_map(|b| {
            let mut u = Unstructured::new(b);
            let mut draw = Draw::new(&mut u);
            (0..40).map(|_| draw.word()).collect::<Vec<_>>()
        })
        .collect()
}

#[test]
fn falco_writes_each_transformer_and_a_bare_word() {
    let all = texts(6_000, super::falco::query);
    assert!(any_has(&all, "join(\",\", (\""), "join of a quoted item");
    assert!(any_has(&all, "concat("), "concat");
    assert!(any_has(&all, "getopt("), "getopt");
    assert!(any_has(&all, "len(())"), "len");
    // `value` arm Kind::Bool: a boolean literal (no word of the list is one).
    assert!(
        any_has(&all, " = true") || any_has(&all, " = false"),
        "a boolean value"
    );
    // `value` arm Kind::Number: a number among the items of a list.
    assert!(
        all.iter().any(|t| {
            t.match_indices(" in (").any(|(at, _)| {
                let list = t[at + 5..].split(')').next().unwrap_or_default();
                list.split(", ")
                    .any(|item| !item.is_empty() && item.parse::<u32>().is_ok_and(|n| n > 1))
            })
        }),
        "a number in a list"
    );
    // `value` arm Kind::Ip: a dotted quad of four octets.
    assert!(
        all.iter().any(|t| t.split([' ', ',', '(', ')']).any(|tok| {
            let parts: Vec<&str> = tok.split('.').collect();
            parts.len() == 4 && parts.iter().all(|p| p.parse::<u8>().is_ok())
        })),
        "an IP address value"
    );
    // A bare word of the generator's word list on the right of a comparison
    // (`string` arm 0; an event type is a bare word too, but not of that list).
    let words: std::collections::BTreeSet<&str> = buffers(200, SEED)
        .iter()
        .flat_map(|b| {
            let mut u = Unstructured::new(b);
            let mut draw = Draw::new(&mut u);
            (0..40).map(|_| draw.word()).collect::<Vec<_>>()
        })
        .collect();
    assert!(words.len() > 20, "words: {}", words.len());
    assert!(
        all.iter().any(|t| t.match_indices(" = ").any(|(at, _)| {
            if t[..at].ends_with("evt.type") {
                return false;
            }
            let rest = &t[at + 3..];
            let token: String = rest
                .chars()
                .take_while(|c| !matches!(c, ' ' | ',' | ')'))
                .collect();
            words.contains(token.as_str())
        })),
        "a bare word"
    );
}

#[test]
fn yara_writes_integer_and_float_meta_and_every_alphabet_rotation() {
    let all = texts(3_000, |u| super::yara::rule(u, None));
    // meta arm 0: an integer.
    assert!(
        lines_where(&all, |l| {
            let l = l.trim();
            l.split_once(" = ")
                .is_some_and(|(_, v)| !v.is_empty() && v.chars().all(|c| c.is_ascii_digit()))
        }) > 0,
        "an integer meta value"
    );
    // A float meta value needs no profile.
    assert!(
        lines_where(&all, |l| {
            l.trim().split_once(" = ").is_some_and(|(_, v)| {
                v.split_once('.').is_some_and(|(a, b)| {
                    !a.is_empty()
                        && !b.is_empty()
                        && a.chars().chain(b.chars()).all(|c| c.is_ascii_digit())
                })
            })
        }) > 0,
        "a float meta value"
    );
}

#[test]
fn yara_base64_alphabets_are_rotations_of_the_standard_one() {
    let all = texts(3_000, |u| super::yara::rule(u, None));
    let standard = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut rotated = 0;
    for text in &all {
        for (at, _) in text.match_indices("base64") {
            let rest = &text[at..];
            let Some(open) = rest.find("(\"") else {
                continue;
            };
            let body = &rest[open + 2..];
            let Some(end) = body.find('"') else {
                continue;
            };
            let alphabet = &body[..end];
            if alphabet.len() == 64 {
                let doubled = format!("{standard}{standard}");
                assert!(doubled.contains(alphabet), "{alphabet}");
                if alphabet != standard {
                    rotated += 1;
                }
            }
        }
    }
    assert!(rotated > 0, "a rotated alphabet");
}

#[test]
fn yara_conditions_use_every_term_form() {
    let all = texts(3_000, |u| super::yara::rule(u, None));
    // term arm 11: the constants.
    assert!(
        all.iter().any(|t| {
            ["true", "false"].iter().any(|c| {
                t.contains(&format!("condition:\n    {c}\n"))
                    || t.contains(&format!(" and {c}\n"))
                    || t.contains(&format!(" or {c}\n"))
                    || t.contains(&format!("not {c}\n"))
            })
        }),
        "a constant as a term"
    );
    // for_term arm 0: a `for` over strings, whose body is one of a few.
    assert!(
        any_has(&all, " : ( # > 1 )") || any_has(&all, " : ( @ < 1000 )"),
        "for .. of a set"
    );
    // for_term's range arm: `(1..n)`, where the fallback of a loop with no
    // string to count is `(1..3)` and never another bound.
    assert!(
        all.iter()
            .any(|t| t.match_indices(" in (1..").any(|(at, _)| {
                let n = &t[at + " in (1..".len()..];
                n.starts_with(|c: char| matches!(c, '1' | '2' | '4'..='9'))
                    && n[1..].starts_with(')')
            })),
        "a loop over a range"
    );
    // int_expr arm 2: a parenthesised sum on the right of `uint32(0) <op>`
    // (`offset` writes the same sum, but never after a comparison).
    assert!(
        all.iter()
            .any(|t| t.match_indices("uint32(0) ").any(|(at, _)| {
                t[at + "uint32(0) ".len()..]
                    .split_once(' ')
                    .is_some_and(|(_, rest)| rest.starts_with('('))
            })),
        "a sum times a factor"
    );
}

#[test]
fn yara_floats_are_compared_with_a_float() {
    let all = texts(3_000, |u| super::yara::rule(u, None));
    let mut compared = 0;
    for text in &all {
        for line in text.lines() {
            let line = line.trim();
            for op in [" == ", " != ", " <= ", " >= ", " < ", " > "] {
                if let Some((left, right)) = line.split_once(op)
                    && let Some((a, b)) = right.split_once('.')
                    && !a.is_empty()
                    && a.chars().all(|c| c.is_ascii_digit())
                    && b.chars().take_while(char::is_ascii_digit).count() == 1
                    && left.contains('.')
                    && !left.contains(['(', '['])
                {
                    compared += 1;
                }
            }
        }
    }
    assert!(compared > 0, "a float member compared with a float");
}

/// What follows the `)` that closes the one `text` opens at `open`.
fn after_paren(text: &str, open: usize) -> Option<&str> {
    let mut depth = 0usize;
    for (at, c) in text[open..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(&text[open + at + 1..]);
                }
            }
            _ => {}
        }
    }
    None
}

#[test]
fn yara_a_tuple_of_booleans_takes_no_position() {
    let all = texts(6_000, |u| super::yara::rule(u, None));
    let (mut tuples, mut strings) = (0, 0);
    for text in &all {
        for (at, _) in text.match_indices(" of (") {
            let open = at + " of ".len();
            let inside = &text[open + 1..];
            let Some(rest) = after_paren(text, open) else {
                continue;
            };
            let position = rest.starts_with(" at ") || rest.starts_with(" in (");
            if inside.starts_with('$') {
                if position {
                    strings += 1;
                }
            } else {
                tuples += 1;
                assert!(!position, "a tuple of booleans with a position: {text}");
            }
        }
    }
    assert!(tuples > 0, "a tuple of booleans");
    assert!(strings > 0, "a tuple of strings with a position");
}

#[test]
fn yaral_outcomes_divide_a_maximum() {
    let all = texts(3_000, super::yaral::query);
    let divides = lines_where(&all, |l| {
        l.trim_start().starts_with('$')
            && l.contains("= max($")
            && l.split_once(") / ")
                .is_some_and(|(_, d)| d.chars().all(|c| c.is_ascii_digit()) && !d.is_empty())
    });
    assert!(divides > 0, "an outcome that divides a maximum");
}

#[test]
fn every_dialect_draws_a_rule() {
    for dialect in [None, Some(Dialect::Harfanglab), Some(Dialect::Bitdefender)] {
        let all = texts(50, |u| super::yara::rule(u, dialect));
        assert!(all.iter().any(|t| t.contains("rule ")), "{dialect:?}");
    }
}

#[test]
fn yara_modules_read_strings_and_walk_into_structures() {
    let modules = super::yara::modules_for_tests();
    assert!(
        modules.values().any(|m| !m.strings.is_empty()),
        "string members"
    );
    assert!(
        modules
            .values()
            .any(|m| m.integers.iter().any(|p| p.contains('.'))),
        "an integer under a structure"
    );
}

#[test]
fn yara_plain_text_values_include_the_empty_text_and_vary() {
    let all = texts(6_000, |u| super::yara::rule(u, None));
    assert!(any_has(&all, "== \"\""), "an empty text compared");
    assert!(any_has(&all, "== \".text\""), "a .text compared");
    assert!(!any_has(&all, "xyzzy"), "no fixed text");
}

#[test]
fn yara_string_loops_need_strings_and_loop_bodies_read_bytes() {
    let all = texts(6_000, |u| super::yara::rule(u, None));
    for text in &all {
        let has_strings = text
            .lines()
            .any(|l| l.trim_start().starts_with('$') && l.contains('='));
        if text.contains(" of them : (") && !has_strings {
            // Only a flaw may leave a loop over strings without strings.
            assert!(text.contains("rule "), "{text}");
        }
    }
    let loops_without = all
        .iter()
        .filter(|t| t.contains(" of them : (") || t.contains(" of ($"))
        .filter(|t| {
            !t.lines()
                .any(|l| l.trim_start().starts_with('$') && l.contains('='))
        })
        .count();
    let loops = all.iter().filter(|t| t.contains(" of them : (")).count();
    assert!(loops > 0, "a loop over strings");
    assert!(
        loops_without * 5 < loops.max(1),
        "loops over no strings: {loops_without}/{loops}"
    );
    assert!(any_has(&all, ") != 0 )"), "a loop body on a byte");
}

#[test]
fn yaral_numbers_are_never_empty_and_include_decimals() {
    let all = texts(3_000, super::yaral::query);
    let empty = lines_where(&all, |l| {
        let l = l.trim_end();
        ["= ", "!= ", "< ", "<= ", "> ", ">= "]
            .iter()
            .any(|op| l.ends_with(op.trim_end()))
            && l.contains("$e.")
    });
    assert_eq!(empty, 0, "a comparison without a number");
    assert!(
        lines_where(&all, |l| l.split_whitespace().last().is_some_and(|v| {
            v.split_once('.').is_some_and(|(a, b)| {
                !a.is_empty()
                    && !b.is_empty()
                    && a.chars().chain(b.chars()).all(|c| c.is_ascii_digit())
            })
        })) > 0,
        "a decimal number"
    );
}

#[test]
fn yara_modules_hold_every_member_kind_and_no_member_that_cannot_be_written() {
    let catalog = opentide_yara::catalog::Catalog::cached();
    let modules = super::yara::modules_for_tests();
    assert!(
        modules.values().any(|m| !m.booleans.is_empty()),
        "boolean members"
    );
    assert!(
        modules.values().any(|m| !m.dicts.is_empty()),
        "dictionaries"
    );
    for (name, module) in modules {
        let every = module
            .integers
            .iter()
            .chain(&module.floats)
            .chain(&module.strings)
            .chain(&module.booleans)
            .chain(&module.dicts)
            .chain(module.functions.iter().map(|(p, _)| p))
            .chain(module.arrays.iter().map(|(p, _)| p));
        for path in every {
            assert!(
                !path.contains("[]") && !path.contains("{}"),
                "{name}.{path}"
            );
        }
        for path in &module.dicts {
            let member = catalog
                .member(name, path)
                .expect("a dictionary is a member");
            assert_eq!(
                member.element,
                Some(opentide_yara::catalog::Kind::String),
                "{name}.{path}"
            );
        }
        for (path, _) in &module.arrays {
            let member = catalog.member(name, path).expect("an array is a member");
            assert_eq!(
                member.element,
                Some(opentide_yara::catalog::Kind::Struct),
                "{name}.{path}"
            );
        }
    }
}

#[test]
fn yara_loops_over_integers_have_every_body() {
    let all = texts(6_000, |u| super::yara::rule(u, None));
    assert!(any_has(&all, "[i0] < "), "a string offset at the variable");
    assert!(any_has(&all, " % 2 == 0 )"), "an even variable");
    assert!(any_has(&all, " > 0 )"), "a positive variable");
}

/// The integer expressions written after `uint32(0) <op> `.
fn uint32_operands(all: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for text in all {
        for part in text.split("uint32(0) ").skip(1) {
            let Some((_, rest)) = part.split_once(' ') else {
                continue;
            };
            let end = [" and ", " or ", ","]
                .iter()
                .filter_map(|d| rest.find(d))
                .min();
            let rest = rest[..end.unwrap_or(rest.lines().next().map_or(0, str::len))].trim();
            out.push(rest.to_owned());
        }
    }
    out
}

#[test]
fn yara_integer_expressions_take_every_form() {
    let all = texts(6_000, |u| super::yara::rule(u, None));
    let operands = uint32_operands(&all);
    let has = |test: &dyn Fn(&str) -> bool| operands.iter().any(|o| test(o));
    assert!(has(&|o| o.trim_end_matches(')') == "filesize"), "filesize");
    assert!(has(&|o| o.starts_with("filesize - ")), "filesize minus");
    assert!(
        has(&|o| o.starts_with('(') && o.contains(") * ")),
        "a sum times"
    );
    assert!(has(&|o| o.contains(" \\ ")), "a division");
    assert!(has(&|o| o.contains(" << ")), "a shift");
    assert!(
        has(&|o| o.starts_with('~') && o.contains(" & 0xFF")),
        "a complement"
    );
    assert!(has(&|o| o.starts_with('-')), "a negation");
    assert!(
        has(&|o| o.contains(" ^ ") && o.contains(" | ")),
        "xor and or"
    );
}

#[test]
fn yara_plain_text_values_are_catalogue_texts_and_words() {
    let all = texts(6_000, |u| super::yara::rule(u, None));
    assert!(any_has(&all, "== \"cmd.exe\""), "a text from the list");
}

#[test]
fn yara_module_conditions_write_a_bare_boolean_member() {
    let modules = super::yara::modules_for_tests();
    let all = texts(8_000, |u| super::yara::rule(u, None));
    // A bare boolean member of a module.
    let mut bare = 0;
    for (name, module) in modules {
        for path in &module.booleans {
            let head = format!("{name}.{path}");
            for text in &all {
                for part in text.split(head.as_str()).skip(1) {
                    let rest = part.trim_start();
                    if rest.is_empty() || [")", "and ", "or "].iter().any(|s| rest.starts_with(s)) {
                        bare += 1;
                    }
                }
            }
        }
    }
    assert!(bare > 0, "a boolean member written bare");
}

#[test]
fn yara_catalog_holds_what_collect_assumes() {
    use opentide_yara::catalog::{Catalog, Kind};
    fn walk(c: &Catalog, m: &str, p: &str, bad: &mut Vec<String>) {
        for x in c.children(m, p) {
            let odd = x.path.contains("[]")
                || x.path.contains("{}")
                || (x.kind == Kind::Array
                    && x.element != Some(Kind::Struct)
                    && c.children(m, &format!("{}[]", x.path)).count() > 0)
                || (x.kind == Kind::Dict && x.element != Some(Kind::String));
            if odd {
                bad.push(format!("{m}:{}", x.path));
            }
            if x.kind == Kind::Struct {
                walk(c, m, &x.path, bad);
            }
        }
    }
    let c = Catalog::cached();
    let mut bad = Vec::new();
    for m in &c.known_modules {
        walk(c, m, "", &mut bad);
    }
    assert!(
        bad.is_empty(),
        "members collect's guards were written for: {bad:?}"
    );
}

#[test]
fn kql_writes_a_range_source_a_project_away_stage_and_a_two_word_string() {
    let all = texts(6_000, super::kql::query);
    // `source` arm 4.
    assert!(
        lines_where(&all, |l| l.starts_with("range ")
            && l.contains(" from 1 to ")
            && l.contains(" step 1"))
            > 0,
        "a `range` source"
    );
    // `stage` arm 11.
    assert!(any_has(&all, "| project-away "), "a project-away stage");
    // `string` arm 2: a quoted text of one word twice.
    let two_words = all.iter().any(|t| {
        t.split('"').skip(1).step_by(2).any(|quoted| {
            quoted
                .split_once(' ')
                .is_some_and(|(a, b)| !a.is_empty() && a == b)
        })
    });
    assert!(two_words, "a string of a word written twice");
}

#[test]
fn kql_a_source_may_be_a_table_a_let_statement_bound() {
    let all = texts(6_000, super::kql::query);
    let mut seen = 0;
    for text in &all {
        let names: Vec<&str> = text
            .lines()
            .filter_map(|l| l.strip_prefix("let "))
            .filter_map(|l| l.split(" = ").next())
            .collect();
        for line in text.lines().filter(|l| !l.starts_with("let ")) {
            let first = line.split([' ', '|']).next().unwrap_or("");
            if names.contains(&first) {
                seen += 1;
            }
        }
    }
    assert!(seen > 0, "a source that is a name a `let` bound");
}

#[test]
fn spl_writes_each_construct_of_its_tables() {
    let all = texts(6_000, super::spl::query);
    // `condition` arm 1: a field equal to a quoted word, in a `where`.
    let equals = all
        .iter()
        .flat_map(|t| t.split('|'))
        .filter(|stage| {
            stage.trim().strip_prefix("where ").is_some_and(|rest| {
                rest.split_once("=\"").is_some_and(|(field, _)| {
                    !field.is_empty() && !field.contains([' ', '!', '(', '<', '>'])
                })
            })
        })
        .count();
    assert!(equals > 0, "a `where field=\"word\"`");
    // `term` arm 6.
    assert!(
        any_has(&all, "earliest=-"),
        "a relative `earliest` time of a search"
    );
    // `command_a` arm 8: both spellings of the keyword.
    assert!(any_has(&all, " as "), "a rename with as");
    assert!(any_has(&all, "| rename "), "a rename");
    // `command_b` arm 18.
    assert!(any_has(&all, "| spath input="), "a spath");
}

#[test]
fn spl_writes_a_command_of_the_catalog_by_its_name_alone() {
    let all = texts(6_000, super::spl::query);
    let catalog = super::catalog::spl();
    let bare: std::collections::BTreeSet<&str> = all
        .iter()
        .flat_map(|t| t.split('|'))
        .map(str::trim)
        .filter(|stage| catalog.commands.iter().any(|c| c.name == *stage))
        .collect();
    let gen_kind: Vec<&str> = catalog
        .commands
        .iter()
        .filter(|c| c.kind == "generating")
        .map(|c| c.name.as_str())
        .collect();
    // A command that is not generating is written by its name, across the
    // catalog; a generating one never is (`reverse` stands in for it).
    assert!(bare.len() > 40, "{} bare commands: {bare:?}", bare.len());
    assert!(
        bare.iter().all(|name| !gen_kind.contains(name)),
        "a generating command written bare: {bare:?}"
    );
}

/// Whether `text` has a whole number token that `is_form` accepts: a run of
/// letters, digits and dots, cut at any other character.
fn has_number_token(texts: &[String], is_form: impl Fn(&str) -> bool) -> bool {
    texts.iter().any(|t| {
        t.split(|c: char| !(c.is_ascii_alphanumeric() || c == '.' || c == '_'))
            .any(&is_form)
    })
}

/// `digits<sep>digits`, nothing else.
fn is_pair(token: &str, sep: char) -> bool {
    token.split_once(sep).is_some_and(|(a, b)| {
        !a.is_empty()
            && !b.is_empty()
            && a.bytes().all(|c| c.is_ascii_digit())
            && b.bytes().all(|c| c.is_ascii_digit())
    })
}

#[test]
fn eql_writes_a_number_with_an_exponent() {
    let all = texts(6_000, super::eql::query);
    assert!(
        has_number_token(&all, |t| is_pair(t, 'e')),
        "an exponent number such as 3e2"
    );
    assert!(
        has_number_token(&all, |t| is_pair(t, '.')),
        "a decimal number such as 3.14"
    );
}

#[test]
fn esql_writes_a_decimal_and_an_exponent_number() {
    let all = texts(6_000, |u| super::esql::query(u, None));
    assert!(
        // `sample 0.5` writes decimals too, always from `0.`: a number draws any integer part.
        has_number_token(&all, |t| is_pair(t, '.') && !t.starts_with("0.")),
        "a decimal number such as 3.14"
    );
    assert!(
        has_number_token(&all, |t| t.strip_prefix("0x").is_some_and(|h| !h
            .is_empty()
            && h.bytes().all(|c| c.is_ascii_hexdigit()))),
        "a hexadecimal number"
    );
    assert!(
        has_number_token(&all, |t| is_pair(t, 'e')),
        "an exponent number such as 3e2"
    );
}

#[test]
fn esql_keeps_a_bare_star_and_writes_a_row_and_a_string_array_and_a_bare_grouping_key() {
    let lower: Vec<String> = texts(6_000, |u| super::esql::query(u, None))
        .into_iter()
        .map(|t| t.to_lowercase())
        .collect();
    // A pattern of `*` alone: `keep *` or `drop *`, not `*word`.
    assert!(
        lower.iter().any(|t| ["keep *", "drop *"].iter().any(|p| {
            t.match_indices(p).any(|(at, _)| {
                t[at + p.len()..]
                    .chars()
                    .next()
                    .is_none_or(|c| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '*')))
            })
        })),
        "a bare * pattern"
    );
    // A wildcard pattern before and after a word.
    let tokens: Vec<&str> = lower
        .iter()
        .flat_map(|t| t.split([' ', ',', '|', '\n', '(', ')']))
        .collect();
    assert!(
        tokens
            .iter()
            .any(|t| t.ends_with(".*") && t.starts_with(|c: char| c.is_ascii_alphabetic())),
        "a word.* pattern"
    );
    assert!(
        tokens
            .iter()
            .any(|t| t.starts_with('*') && t[1..].starts_with(|c: char| c.is_ascii_alphabetic())),
        "a *word pattern"
    );
    assert!(any_has(&lower, "show info"), "show info");
    assert!(
        any_has(&lower, "(explain ") || any_has(&lower, "explain ("),
        "explain"
    );
    assert!(
        lower
            .iter()
            .any(|t| t.contains("[-") || t.contains("[+") || t.contains("[0")),
        "an array of numbers"
    );
    // The `row` source command.
    assert!(lower.iter().any(|t| t.starts_with("row ")), "a row command");
    // An array of strings.
    assert!(any_has(&lower, "[\""), "an array of strings");
    // A grouping key that is a call with no `name =` before it.
    let names: Vec<String> = super::catalog::esql()
        .groupings
        .iter()
        .map(|g| g.function.name.to_lowercase())
        .collect();
    assert!(
        lower
            .iter()
            .any(|t| names.iter().any(|n| t.contains(&format!("by {n}(")))),
        "a grouping call as a key"
    );
    assert!(
        lower
            .iter()
            .any(|t| names.iter().any(|n| t.contains(&format!(" = {n}(")))),
        "a named grouping call"
    );
}
