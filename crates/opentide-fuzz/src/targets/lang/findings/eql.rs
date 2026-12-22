//! EQL: what the analysis says, held to the text where Elasticsearch's EQL decides
//! it (#3604). The target's other checks hold for an analysis that reports a
//! sequence of two queries as too short, highlights no keyword or answers no
//! request; each of these fails it, and holds of every input:
//!
//! - `sequence`: "a sequence requires a minimum of 2 queries, found [N]" has N
//!   under 2, and "cannot contain more than M queries, found [N]" has N over M.
//! - `hint`: `eql_maxspan_missing` is a hint, as the engine's reference names it
//!   (`docs/engine/LANGUAGE.md`): advice, not a problem an editor marks.
//! - `comparison`: a field-to-field comparison error has a field on both sides,
//!   no literal, and neither is optional (`?a`, which the engine warns of).
//! - `nested`: a block comment that runs past its first `*/` (Elasticsearch nests
//!   them, other tools do not) is said to.
//! - `keyword`: in a text that parses, each `where` (case-sensitive) the lexer reads is
//!   highlighted as a keyword.
//! - `comment`: no finding lies inside a `//` comment, which holds no query.
//! - `call`: in a text that parses, at a function the highlight names, hover
//!   explains it exactly when signature help inside its parentheses gives its
//!   signature.
//! - `ecs`: `ecs_diagnostics`, which a Tide rule over ECS indices adds: in a text
//!   that parses, with one arithmetic operator, a field ECS maps as a string
//!   beside it and a number is a mismatch about that operator.
//! - `symbol`: the kind the lexer gives an operator or a bracket is described, in
//!   a syntax error or a tree, by that symbol in backticks.

use opentide_analysis::HighlightToken;
use opentide_core::{Diagnostic, LineIndex, Severity, codes};
use opentide_eql::SyntaxKind;

use crate::known;

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    // What a broken text recovers to is the engine's own: `keyword` and `call` read a
    // text that parses.
    let parses = !diagnostics.iter().any(|d| d.code == codes::EQL_PARSE_ERROR);
    let faults = [
        ("eql_sequence", sequence_fault(diagnostics)),
        ("eql_hint", hint_fault(diagnostics)),
        ("eql_comparison", comparison_fault(text, diagnostics)),
        (
            "eql_keyword",
            parses.then(|| keyword_fault(text, tokens)).flatten(),
        ),
        ("eql_comment", comment_fault(text, diagnostics, tokens)),
        ("eql_nested", nested_fault(text, diagnostics, tokens)),
        (
            "eql_call",
            parses.then(|| call_fault(text, tokens)).flatten(),
        ),
        (
            "eql_ecs",
            parses
                .then(|| ecs_fault(text, &opentide_eql::ecs_diagnostics(text)))
                .flatten(),
        ),
        ("eql_symbol", symbol_fault(text)),
    ];
    for (code, fault) in faults {
        if let Some(fault) = fault {
            known::fail(code, &format!("{code}: {fault}: `{}`", text.escape_debug()));
            return;
        }
    }
}

/// The number between `[` and `]` after `found ` in `message`.
fn found(message: &str) -> Option<u64> {
    let rest = message.split_once("found [")?.1;
    rest.split_once(']')?.0.parse().ok()
}

/// `sequence`: what a sequence's count message says agrees with its number.
fn sequence_fault(diagnostics: &[Diagnostic]) -> Option<String> {
    diagnostics.iter().find_map(|d| {
        let n = found(&d.message)?;
        if d.message.contains("requires a minimum of 2 queries, found") && n >= 2 {
            return Some(format!("`{}`: {n} queries are enough", d.message));
        }
        let most = d
            .message
            .split_once("cannot contain more than ")
            .and_then(|(_, rest)| rest.split_once(' '))
            .and_then(|(m, _)| m.parse::<u64>().ok());
        most.filter(|m| n <= *m)
            .map(|m| format!("`{}`: {n} queries are not more than {m}", d.message))
    })
}

/// `hint`: a missing `maxspan` is said as a hint.
fn hint_fault(diagnostics: &[Diagnostic]) -> Option<String> {
    diagnostics
        .iter()
        .find(|d| d.code == codes::EQL_MAXSPAN_MISSING && d.severity != Severity::Hint)
        .map(|d| format!("`{}` is a {:?}, not a hint", d.code, d.severity))
}

/// Whether `side` is a literal: a string, a number, or `true`, `false` or `null`.
fn is_literal(side: &str) -> bool {
    let side = side.trim().trim_start_matches(['+', '-']).trim();
    let quoted = |q: char| {
        side.strip_prefix(q)
            .and_then(|rest| rest.strip_suffix(q))
            .is_some_and(|body| !body.contains([q, '\\']))
    };
    quoted('"')
        || quoted('\'')
        // A number starts with a digit or `.`: `inf` and `nan` are field names.
        || (side.starts_with(|c: char| c.is_ascii_digit() || c == '.') && side.parse::<f64>().is_ok())
        // EQL's keywords are case-sensitive: `TRUE` is a field.
        || ["true", "false", "null"].contains(&side)
}

/// Whether `side` is one optional field and nothing else: `?a.b`.
fn is_optional(side: &str) -> bool {
    side.trim().strip_prefix('?').is_some_and(|name| {
        !name.is_empty()
            && name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_'))
    })
}

/// `comparison`: a field-to-field comparison error covers `left op right` with no literal
/// side, `op` the operator its message names.
fn comparison_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let lines = LineIndex::new(text);
    diagnostics
        .iter()
        .filter(|d| {
            d.code == codes::EQL_FIELD_COMPARISON && d.message.contains("with another field")
        })
        .find_map(|d| {
            let (_, rest) = d.message.split_once("(`")?;
            let (operator, _) = rest.split_once("`)")?;
            let covered = text.get(lines.offset(d.range.start)..lines.offset(d.range.end))?;
            let (left, right) = covered.split_once(operator)?;
            if is_literal(left) || is_literal(right) {
                return Some(format!("`{covered}` compares a field with a literal"));
            }
            // An optional field (`?a`) unmapped reads as null: Elasticsearch takes that, and
            // the engine warns.
            (is_optional(left) || is_optional(right))
                .then(|| format!("`{covered}` has an optional side, and is an error"))
        })
}

/// `nested`: each block comment highlight token that runs past its first `*/` has a
/// nested-comment finding over it.
fn nested_fault(
    text: &str,
    diagnostics: &[Diagnostic],
    tokens: &[HighlightToken],
) -> Option<String> {
    let lines = LineIndex::new(text);
    tokens
        .iter()
        .filter(|t| t.capture == "comment")
        .filter_map(|t| Some((t, text.get(t.span.start..t.span.end)?)))
        .filter(|(_, c)| {
            // The first `*/` after the opening `/*` (whose `*` it may not share: `/*/`).
            c.strip_prefix("/*")
                .and_then(|body| body.find("*/"))
                .is_some_and(|at| at + 4 < c.len())
        })
        .find_map(|(t, comment)| {
            let said = diagnostics.iter().any(|d| {
                d.code == codes::EQL_NESTED_COMMENT
                    && lines.offset(d.range.start) == t.span.start
                    && lines.offset(d.range.end) == t.span.end
            });
            (!said).then(|| format!("`{comment}` runs past its first `*/`, and is not said to"))
        })
}

/// `keyword`: each `where` lexeme has a highlight token over it, a keyword.
fn keyword_fault(text: &str, tokens: &[HighlightToken]) -> Option<String> {
    for lexeme in opentide_eql::lexer::lex(text) {
        let range = std::ops::Range::<usize>::from(lexeme.range);
        if text.get(range.clone()) != Some("where") {
            continue;
        }
        let capture = tokens
            .iter()
            .find(|t| t.span.start == range.start && t.span.end == range.end)
            .map(|t| t.capture.as_str());
        if capture != Some("keyword") {
            return Some(format!(
                "the `where` at byte {} is highlighted {capture:?}",
                range.start
            ));
        }
    }
    None
}

/// `comment`: no finding's range lies inside a `//` comment's highlight token.
fn comment_fault(
    text: &str,
    diagnostics: &[Diagnostic],
    tokens: &[HighlightToken],
) -> Option<String> {
    let lines = LineIndex::new(text);
    let comments: Vec<_> = tokens
        .iter()
        .filter(|t| {
            t.capture == "comment"
                && text
                    .get(t.span.start..t.span.end)
                    .is_some_and(|c| c.starts_with("//"))
        })
        .collect();
    diagnostics.iter().find_map(|d| {
        let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
        comments
            .iter()
            .find(|c| c.span.start < start && end <= c.span.end)
            .map(|_| format!("`{}` lies inside a line comment ({start}..{end})", d.code))
    })
}

/// `call`: at each function name the highlight names (up to a few), with `(` right after
/// it, hover and signature help agree: hover explains the function (`**name**`) exactly
/// when signature help inside the parentheses gives its signature (`name(...)`). A name
/// the catalog does not have gets neither.
fn call_fault(text: &str, tokens: &[HighlightToken]) -> Option<String> {
    let calls = tokens
        .iter()
        .filter(|t| t.capture.starts_with("function"))
        .filter(|t| text.as_bytes().get(t.span.end) == Some(&b'('))
        .take(4);
    for token in calls {
        let name = text.get(token.span.start..token.span.end)?;
        let hover = opentide_eql::hover(text, token.span.start).unwrap_or_default();
        let label = opentide_eql::signature_help(text, token.span.end + 1)
            .and_then(|help| help.signatures.into_iter().next())
            .map(|s| s.label)
            .unwrap_or_default();
        if let Some(fault) = disagree(name, &hover, &label) {
            return Some(fault);
        }
    }
    None
}

/// What hover's answer (`hover`) and signature help's label (`label`) at the function
/// `name` say against each other, if they disagree.
fn disagree(name: &str, hover: &str, label: &str) -> Option<String> {
    let bare = name.trim_end_matches('~').to_ascii_lowercase();
    let explained = hover.to_ascii_lowercase().contains(&format!("**{bare}**"));
    let signed = label.to_ascii_lowercase().starts_with(&format!("{bare}("));
    (explained != signed).then(|| {
        format!(
            "at the function `{name}` hover answers `{}` and signature help `{label}`",
            hover.escape_debug()
        )
    })
}

/// The dotted names of `text` beside an arithmetic operator and a number (`a.b + 1`,
/// `1 * a.b`), when the text has no quote, comment, `?` or backtick to read past.
fn arithmetic_fields(text: &str) -> Vec<(&str, &str)> {
    if text.contains(['"', '\'', '/', '?', '`', '[', '~']) {
        return Vec::new();
    }
    let words: Vec<&str> = text.split_whitespace().collect();
    let dotted = |w: &str| {
        w.contains('.')
            && w.split('.').all(|p| {
                !p.is_empty()
                    && p.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                    && p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            })
    };
    let number = |w: &str| !w.is_empty() && w.chars().all(|c| c.is_ascii_digit());
    // One operator only: with two, the one beside a field need not be the one its
    // level applies (`1 + a.b * 2`).
    let operators = words
        .iter()
        .filter(|w| matches!(**w, "+" | "-" | "*" | "/" | "%"))
        .count();
    if operators != 1 {
        return Vec::new();
    }
    let mut out = Vec::new();
    for triple in words.windows(3) {
        let [a, op, b] = triple else { continue };
        if !matches!(*op, "+" | "-" | "*" | "%") {
            continue;
        }
        if dotted(a) && number(b) {
            out.push((*a, *op));
        } else if number(a) && dotted(b) {
            out.push((*b, *op));
        }
    }
    out
}

/// `ecs`: a field ECS maps as a string, in arithmetic with a number, has a mismatch that
/// names it and the operator.
fn ecs_fault(text: &str, found: &[Diagnostic]) -> Option<String> {
    arithmetic_fields(text)
        .into_iter()
        .find_map(|(field, operator)| {
            let (value_type, _) = opentide_ecs::field_type(field)?;
            let named = found.iter().any(|d| {
                d.code == codes::ECS_TYPE_MISMATCH
                    && d.message.starts_with(&format!("`{field}`"))
                    && d.message.contains(&format!("(`{operator}`)"))
            });
            (value_type == opentide_ecs::ValueType::String && !named).then(|| {
                format!("the string field `{field}` under `{operator}` is no mismatch about it")
            })
        })
}

/// EQL's symbols: each is the whole text of one token kind.
const SYMBOLS: [&str; 22] = [
    "|", "=", "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/", "%", "(", ")", "[", "]", "![",
    ",", ".", ":", "?",
];

/// `symbol`: the first token that is a symbol and that its kind describes as anything but
/// that symbol.
fn symbol_fault(text: &str) -> Option<String> {
    opentide_eql::lexer::lex(text).iter().find_map(|lexeme| {
        let (start, end) = (lexeme.range.start().into(), lexeme.range.end().into());
        let symbol = text.get(start..end).filter(|t| SYMBOLS.contains(t))?;
        symbol_described(symbol, SyntaxKind::from_raw(lexeme.kind).describe())
    })
}

/// What `described`, the description of the kind of the token `symbol`, says wrong, if it does.
fn symbol_described(symbol: &str, described: &str) -> Option<String> {
    (described != format!("`{symbol}`"))
        .then(|| format!("the token `{symbol}` is described as `{described}`"))
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::*;

    fn analysis(text: &str) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
        let found = opentide_eql::analyze(text);
        (found.diagnostics, found.tokens)
    }

    fn finding(text: &str, start: usize, end: usize, code: &str, message: &str) -> Diagnostic {
        Diagnostic::error(
            code,
            message,
            LineIndex::new(text).range(ByteSpan::new(start, end)),
        )
    }

    /// The seeds of `seeds/eql` that put these checks on the replay's path pass.
    #[test]
    fn the_seeds_pass() {
        for text in SEEDS {
            let (diagnostics, tokens) = analysis(text);
            exercise(text, &diagnostics, &tokens);
        }
    }

    /// The texts of the seeds this module adds.
    const SEEDS: [&str; 8] = [
        "sequence [process where true] [file where true]",
        "process where process.name == \"a\"",
        "process where true // x /* /* */ */",
        "process where length(process.name) > 1",
        "process where process.name + 1 == 2",
        "process where 1 + 2 + \"a\" == 2",
        "process where process.name == ?process.parent.name",
        "process where true /* a /* b */ c */",
    ];

    #[test]
    fn a_symbol_is_described_by_its_text() {
        // Every symbol is a token of its own, read and described as itself.
        for symbol in SYMBOLS {
            let lexemes = opentide_eql::lexer::lex(symbol);
            assert_eq!(lexemes.len(), 1, "{symbol}");
            assert_eq!(symbol_fault(symbol), None);
            assert!(symbol_described(symbol, "").is_some(), "{symbol}");
        }
        assert!(symbol_described("+", "`-`").is_some());
        // A string, a comment and an error token are no symbol, whatever they hold.
        assert_eq!(symbol_fault("\"+\" /* + */ & é"), None);
    }

    #[test]
    fn a_count_message_agrees_with_its_number() {
        let say = |m: &str| vec![finding("x", 0, 1, codes::EQL_PARSE_ERROR, m)];
        assert_eq!(found("found [12]"), Some(12));
        assert_eq!(found("found []"), None);
        assert_eq!(
            sequence_fault(&say(
                "a sequence requires a minimum of 2 queries, found [1]"
            )),
            None
        );
        assert!(
            sequence_fault(&say(
                "a sequence requires a minimum of 2 queries, found [2]"
            ))
            .is_some()
        );
        let most = |n: u64| {
            format!("a sequence cannot contain more than 256 queries after `runs`, found [{n}]")
        };
        assert_eq!(sequence_fault(&say(&most(257))), None);
        assert!(sequence_fault(&say(&most(256))).is_some());
        assert!(sequence_fault(&say(&most(2))).is_some());
        assert_eq!(
            sequence_fault(&analysis("sequence [process where true]").0),
            None
        );
    }

    #[test]
    fn a_missing_maxspan_is_a_hint() {
        let (diagnostics, _) = analysis(SEEDS[0]);
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == codes::EQL_MAXSPAN_MISSING)
        );
        assert_eq!(hint_fault(&diagnostics), None);
        let mut warned = diagnostics.clone();
        for d in &mut warned {
            d.severity = Severity::Warning;
        }
        assert!(hint_fault(&warned).is_some());
    }

    #[test]
    fn a_field_comparison_has_no_literal_side() {
        let text = "process where process.name == process.parent.name";
        let (diagnostics, _) = analysis(text);
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == codes::EQL_FIELD_COMPARISON)
        );
        assert_eq!(comparison_fault(text, &diagnostics), None);
        let text = SEEDS[1];
        let message = "Elasticsearch EQL cannot compare a field with another field (`==`); one side must be a constant";
        let wrong = finding(text, 14, 33, codes::EQL_FIELD_COMPARISON, message);
        assert!(comparison_fault(text, &[wrong]).is_some());
        for literal in ["\"a\"", "'a'", " 1.5", "-2", ".5", "true", "null"] {
            assert!(is_literal(literal), "{literal}");
        }
        for side in [
            "a.b",
            "length(a)",
            "truth",
            "+\"\" - a.b",
            "\"a\" + \"b\"",
            "inf",
            "nan",
            "Infinity",
            "TRUE",
        ] {
            assert!(!is_literal(side), "{side}");
        }
        // An optional side: the engine warns, and an error is wrong.
        let text = SEEDS[6];
        let (diagnostics, _) = analysis(text);
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == codes::EQL_FIELD_COMPARISON)
        );
        assert_eq!(comparison_fault(text, &diagnostics), None);
        let error = finding(text, 14, 51, codes::EQL_FIELD_COMPARISON, message);
        assert!(comparison_fault(text, &[error]).is_some_and(|f| f.contains("optional")));
        assert!(is_optional(" ?a.b"));
        assert!(!is_optional("a.b") && !is_optional("?") && !is_optional("?a + 1"));
    }

    #[test]
    fn a_nested_comment_is_said_to_be() {
        let text = SEEDS[7];
        let (diagnostics, tokens) = analysis(text);
        assert_eq!(nested_fault(text, &diagnostics, &tokens), None);
        assert!(nested_fault(text, &[], &tokens).is_some());
        // One that ends at its first `*/` is a comment like any other.
        for plain in ["process where true /* a */", "process where true /*/ a */"] {
            let (_, tokens) = analysis(plain);
            assert_eq!(nested_fault(plain, &[], &tokens), None, "{plain}");
        }
    }

    #[test]
    fn where_is_a_keyword() {
        let (_, tokens) = analysis(SEEDS[1]);
        assert_eq!(keyword_fault(SEEDS[1], &tokens), None);
        // `Where` is a name: EQL's keywords are case-sensitive.
        let named = "Where where true";
        assert_eq!(keyword_fault(named, &analysis(named).1), None);
        assert!(keyword_fault(SEEDS[1], &[]).is_some());
        let mut plain = tokens.clone();
        for t in &mut plain {
            if t.capture == "keyword" {
                t.capture = "variable".to_owned();
            }
        }
        assert!(keyword_fault(SEEDS[1], &plain).is_some());
    }

    #[test]
    fn no_finding_lies_in_a_line_comment() {
        let text = SEEDS[2];
        let (diagnostics, tokens) = analysis(text);
        assert_eq!(comment_fault(text, &diagnostics, &tokens), None);
        let inside = finding(text, 24, 35, "eql_nested_comment", "x");
        assert!(comment_fault(text, std::slice::from_ref(&inside), &tokens).is_some());
        // A block comment's own finding is about it.
        let text = "process where true /* a /* b */ c */";
        let (diagnostics, tokens) = analysis(text);
        assert!(!diagnostics.is_empty());
        assert_eq!(comment_fault(text, &diagnostics, &tokens), None);
    }

    #[test]
    fn a_call_is_explained_and_signed() {
        let text = SEEDS[3];
        let (_, tokens) = analysis(text);
        assert_eq!(call_fault(text, &tokens), None);
        assert!(tokens.iter().any(|t| t.capture.starts_with("function")));
        // A function the catalog does not have: neither answers, and that agrees.
        let unknown = "process where nosuch(process.name) > 1";
        assert_eq!(call_fault(unknown, &analysis(unknown).1), None);
        // One answers and the other does not, either way; both, or neither, agree.
        let hover = "**length** (function)\n\nNumber of characters.";
        assert!(disagree("length", hover, "").is_some());
        assert!(disagree("length", "", "length(<string>)").is_some());
        assert!(disagree("length", "xyzzy", "length(<string>)").is_some());
        assert!(disagree("length", hover, "xyzzy").is_some());
        assert_eq!(disagree("length", hover, "length(<string>)"), None);
        assert_eq!(disagree("Length~", hover, "length(<string>)"), None);
        assert_eq!(disagree("nosuch", "", ""), None);
    }

    #[test]
    fn a_string_field_in_arithmetic_is_a_mismatch() {
        let text = SEEDS[4];
        assert_eq!(arithmetic_fields(text), [("process.name", "+")]);
        // Two operators: which one a field's level applies is the tree's.
        assert!(arithmetic_fields("process where 1 + process.name * 2 == 2").is_empty());
        // A text that does not parse is not held (`ecs_diagnostics` gives it none).
        let broken = "process where process.name + 1 == 2 )";
        let (diagnostics, tokens) = analysis(broken);
        exercise(broken, &diagnostics, &tokens);
        assert_eq!(
            arithmetic_fields("process where 2 * a.b > 1"),
            [("a.b", "*")]
        );
        assert!(arithmetic_fields("process where a.b == \"1\" + 1").is_empty());
        assert!(arithmetic_fields("process where a.b == 1").is_empty());
        let found = opentide_eql::ecs_diagnostics(text);
        assert_eq!(ecs_fault(text, &found), None);
        assert!(ecs_fault(text, &[]).is_some());
        // A mismatch about another operator does not say this one.
        let mut other = found.clone();
        for d in &mut other {
            d.message = d.message.replace("(`+`)", "(`-`)");
        }
        assert!(ecs_fault(text, &other).is_some());
        // A number field in arithmetic, and a field ECS does not know, are fine.
        assert_eq!(
            ecs_fault("process where event.duration + 1 == 2", &[]),
            None
        );
        assert_eq!(ecs_fault("process where no.such + 1 == 2", &[]), None);
    }
}
