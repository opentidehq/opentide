//! Rewrites that must not change what is wrong with a query (#2768): adding
//! comments and whitespace between tokens, renaming a `let`, adding
//! parentheses. The diagnostic codes of the rewritten query are the codes of
//! the query (`oracles::same_codes`), for KQL, SPL, ES|QL and EQL. Only a
//! query that parses is rewritten: what an engine recovers to is its own.

use std::panic::{AssertUnwindSafe, catch_unwind};

use opentide_analysis::LanguageId;
use opentide_core::ByteSpan;

use super::Setting;
use crate::oracles;

/// The rewrites of a text that apply, each named ([`rewrites`] is the fuzz
/// target's; a test feeds a broken one to see the check fail).
pub type Rewriter = fn(LanguageId, &str, &[ByteSpan]) -> Vec<(&'static str, String)>;

/// Holds each rewrite of `text` (as `rewrite` gives them) to the codes of `text`.
pub fn exercise(language: LanguageId, text: &str, setting: &Setting, rewrite: Rewriter) {
    if !matches!(
        language,
        LanguageId::Kql | LanguageId::Spl | LanguageId::Esql | LanguageId::Eql
    ) {
        return;
    }
    let Some(engine) = opentide_analysis::engines::engine(language) else {
        return;
    };
    let found = engine.analyze_for(text, &setting.engine());
    if found
        .diagnostics
        .iter()
        .any(|d| d.code.ends_with("_parse_error"))
    {
        return;
    }
    let spans: Vec<ByteSpan> = found.tokens.iter().map(|t| t.span).collect();
    for (name, rewritten) in rewrite(language, text, &spans) {
        let after = engine
            .analyze_for(&rewritten, &setting.engine())
            .diagnostics;
        let verdict = catch_unwind(AssertUnwindSafe(|| {
            oracles::same_codes(&found.diagnostics, &after);
        }));
        if let Err(payload) = verdict {
            let message = payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|m| (*m).to_owned()))
                .unwrap_or_default();
            panic!(
                "metamorphic ({name}) on {language:?}: {message}\n  query: {}\n  rewritten: {}",
                text.escape_debug(),
                rewritten.escape_debug()
            );
        }
    }
}

/// The comment each language ends a line with or brackets.
fn comment(language: LanguageId, body: &str) -> (String, bool) {
    match language {
        // SPL's comment is bracketed by backticks, and has no end of line.
        LanguageId::Spl => (format!("```{body}```"), false),
        _ => (format!("// {body}"), true),
    }
}

/// The rewrites of `text` that apply, each named.
pub(super) fn rewrites(
    language: LanguageId,
    text: &str,
    tokens: &[ByteSpan],
) -> Vec<(&'static str, String)> {
    let mut out = Vec::new();
    // A comment before and one after.
    let (note, line) = comment(language, "note");
    let sep = if line { "\n" } else { " " };
    out.push(("a comment first", format!("{note}{sep}{text}")));
    out.push(("a comment last", format!("{text}\n{note}")));
    // Whitespace doubled where it lies between tokens.
    let doubled = doubled_gaps(text, tokens);
    if doubled != text {
        out.push(("whitespace doubled between tokens", doubled));
    }
    if language == LanguageId::Kql
        && let Some(renamed) = renamed_let(text)
    {
        out.push(("a let renamed", renamed));
    }
    if let Some(wrapped) = parenthesised(language, text) {
        out.push(("parentheses added", wrapped));
    }
    out
}

/// `text` with each space or line break that is outside every token doubled.
/// One walk over the tokens, which come sorted: linear in the text.
fn doubled_gaps(text: &str, tokens: &[ByteSpan]) -> String {
    let mut out = String::with_capacity(text.len() * 2);
    let mut next = 0usize;
    for (at, ch) in text.char_indices() {
        out.push(ch);
        while tokens.get(next).is_some_and(|t| t.end <= at) {
            next += 1;
        }
        let inside = tokens.get(next).is_some_and(|t| t.start <= at);
        if (ch == ' ' || ch == '\n') && !inside {
            out.push(ch);
        }
    }
    out
}

/// The text with its one `let name =` renamed everywhere, when that is safe
/// to say: no quote or comment in the text to hide a use of the name in, and
/// the name appears as a whole word only.
fn renamed_let(text: &str) -> Option<String> {
    if text.contains(['\'', '"', '`', '/', '@']) || text.contains("renamed_") {
        return None;
    }
    let mut names = Vec::new();
    let mut words = text
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .peekable();
    while let Some(word) = words.next() {
        if word == "let"
            && let Some(name) = words.peek().copied()
            && !name.is_empty()
            && name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            names.push(name);
        }
    }
    let [name] = names.as_slice() else {
        return None;
    };
    // Whole-word replacement by a scan that keeps every other byte.
    let mut out = String::with_capacity(text.len() + 16);
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        if word == name {
            out.push_str("renamed_");
        }
        out.push_str(word);
        word.clear();
    };
    for ch in text.chars() {
        if ch.is_alphanumeric() || ch == '_' {
            word.push(ch);
        } else {
            flush(&mut word, &mut out);
            out.push(ch);
        }
    }
    flush(&mut word, &mut out);
    Some(out)
}

/// Whether the parentheses of `text` close as they open, not counting those inside
/// a string literal (`"("`, with `\"` and `\\` escapes).
fn parentheses_balance(text: &str) -> bool {
    let (mut depth, mut quoted, mut escaped) = (0i64, false, false);
    for c in text.chars() {
        if quoted {
            match c {
                _ if escaped => escaped = false,
                '\\' => escaped = true,
                '"' => quoted = false,
                _ => {}
            }
            continue;
        }
        match c {
            '"' => quoted = true,
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

/// Whether the KQL tree of `text` is one query and nothing else: no `let`,
/// `declare` or other statement beside it (a statement is no expression to
/// put in parentheses: `let x = 1` alone is a query, `(let x = 1)` is not).
fn is_one_query(text: &str) -> bool {
    use opentide_kql::SyntaxKind as K;
    let root = opentide_kql::inspect::tree(text);
    let mut nodes = root.children();
    matches!((nodes.next(), nodes.next()), (Some(only), None) if only.kind() == K::QUERY)
}

/// The text with parentheses put round what they leave the meaning of: a
/// whole KQL tabular expression (with no statement before it), a condition
/// after the last `where` of a pipeline, a whole implicit SPL search.
fn parenthesised(language: LanguageId, text: &str) -> Option<String> {
    let trimmed = text.trim();
    if trimmed.is_empty() || text.contains(['/', '`', '\'', '"']) {
        return None;
    }
    match language {
        // A control command (`.show`) is no expression to put in parentheses,
        // nor is a statement: `let x = 1` alone is a query (it needs no `;`
        // after the last statement), and `(let x = 1)` is not one.
        LanguageId::Kql
            if !text.contains(';') && !trimmed.starts_with('.') && is_one_query(text) =>
        {
            Some(format!("({text}\n)"))
        }
        // An implicit search starts with a `field=value` term: `tstats` and
        // the other commands do not read in parentheses, and a parenthesis
        // the text leaves open is the engine's to forgive.
        LanguageId::Spl
            if !text.contains(['|', '[', '(', ')'])
                && trimmed
                    .split_whitespace()
                    .next()
                    .is_some_and(|w| w.contains('=')) =>
        {
            Some(format!("({text}\n)"))
        }
        LanguageId::Esql | LanguageId::Spl => {
            let lower = text.to_ascii_lowercase();
            let at = lower.rfind("| where ")?;
            let (head, condition) = text.split_at(at + "| where ".len());
            // A `]` is the end of a subsearch the condition is inside of, and a
            // `)` its parentheses had not closed yet (an ES|QL subquery source):
            // the closing parenthesis would land after it. An empty condition has
            // nothing to wrap: `where (\n)` is an empty group, a parse error the
            // query (`spl_empty_command`) is not (#3023).
            (!condition.trim().is_empty()
                && !condition.contains(['|', ']'])
                && parentheses_balance(condition))
            .then(|| format!("{head}({condition}\n)"))
        }
        LanguageId::Eql if !text.contains('|') => {
            let lower = text.to_ascii_lowercase();
            let at = lower.find(" where ")?;
            let (head, condition) = text.split_at(at + " where ".len());
            (!lower.starts_with("sequence")
                && !lower.starts_with("sample")
                && !lower.contains('[')
                && !condition.trim().is_empty())
            .then(|| format!("{head}({condition}\n)"))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_kql_statement_is_not_wrapped_in_parentheses() {
        // `let r=n` alone is a query, and `(let r=n)` is not one (#2979).
        for text in [
            "let r=n",
            "  LET r = 1",
            "\n\nlet r=n",
            "// c\nlet r=n",
            "set notruncation",
            "declare query_parameters(p:int)",
            "alias database d = cluster('c').database('d')",
            "restrict access to (T)",
        ] {
            assert_eq!(parenthesised(LanguageId::Kql, text), None, "{text}");
        }
        assert_eq!(
            parenthesised(LanguageId::Kql, "letter | take 1").as_deref(),
            Some("(letter | take 1\n)")
        );
    }

    #[test]
    fn a_condition_that_ends_a_subsearch_is_not_wrapped() {
        // Wrapping from the `where` of the subsearch to the end of the text
        // would put the closing parenthesis after the `]`.
        let query = "a=1 | where x=1 | appendcols [search b | where y=2 AND z < 3]";
        assert_eq!(parenthesised(LanguageId::Spl, query), None);
        let plain = "a=1 | where y=2 AND z < 3";
        assert_eq!(
            parenthesised(LanguageId::Spl, plain).as_deref(),
            Some("a=1 | where (y=2 AND z < 3\n)")
        );
    }

    #[test]
    fn an_empty_where_condition_is_not_wrapped() {
        // `nd | where ` is an `spl_empty_command`; `nd | where (\n)` is a parse error (#3023).
        for language in [LanguageId::Spl, LanguageId::Esql] {
            for query in ["nd | where ", "from a | where", "from a | where \n "] {
                assert_eq!(
                    parenthesised(language, query),
                    None,
                    "{language:?} {query:?}"
                );
            }
        }
    }

    #[test]
    fn a_condition_inside_a_parenthesised_source_is_not_wrapped() {
        // The `where` ends a subquery of `from (...)`: wrapping to the end of the
        // text would put the closing parenthesis after the rest of the source list.
        let query = "from (from a | where 0.0), logs-*";
        assert_eq!(parenthesised(LanguageId::Esql, query), None);
        assert_eq!(
            parenthesised(LanguageId::Esql, "from a | where x > 1").as_deref(),
            Some("from a | where (x > 1\n)")
        );
    }

    #[test]
    fn parentheses_in_a_string_literal_are_not_counted() {
        assert!(parentheses_balance("x == \"(\" and (y)"));
        assert!(parentheses_balance("x == \"a\\\"(\""));
        assert!(!parentheses_balance("x == \"(\" and y)"));
        assert!(!parentheses_balance("(x"));
        // A string in the text keeps the rewrite from applying at all, and an
        // open parenthesis before the `where` keeps it from wrapping.
        let query = "from (from a | where x == \"(\"), logs";
        assert_eq!(parenthesised(LanguageId::Esql, query), None);
    }
    /// The `let` of a KQL query is renamed everywhere as a whole word, and only
    /// then: names with an underscore, a digit and a leading underscore too.
    #[test]
    fn the_one_let_of_a_query_is_renamed_as_a_whole_word() {
        let cases = [
            ("let x = 1; print x", "let renamed_x = 1; print renamed_x"),
            (
                "let abc = 1; print abc + abcd",
                "let renamed_abc = 1; print renamed_abc + abcd",
            ),
            (
                "let _y = 2; print _y",
                "let renamed__y = 2; print renamed__y",
            ),
            (
                "let a1_b = 3; print a1_b",
                "let renamed_a1_b = 3; print renamed_a1_b",
            ),
            ("LET z = 1; print z\nlet", "LET z = 1; print z\nlet"),
        ];
        for (text, want) in &cases[..4] {
            assert_eq!(renamed_let(text).as_deref(), Some(*want), "{text}");
        }
        // `LET` is not `let`, and a trailing `let` has no name: nothing to rename.
        assert_eq!(renamed_let(cases[4].0), None);
        // A name that starts with a digit is no name.
        assert_eq!(renamed_let("let 1x = 1; print 1x"), None);
        // Two lets, or none, are left alone.
        assert_eq!(renamed_let("let a = 1; let b = 2; print a"), None);
        assert_eq!(renamed_let("print 1"), None);
    }

    /// A quote, a comment, an at sign or an earlier rename in the text keeps the
    /// rewrite from applying: a use of the name could hide there.
    #[test]
    fn a_text_that_could_hide_a_use_of_the_name_is_not_renamed() {
        for hiding in ["'", "\"", "`", "/", "@"] {
            let text = format!("let x = 1; print x {hiding}");
            assert_eq!(renamed_let(&text), None, "{hiding}");
        }
        assert_eq!(renamed_let("let x = 1; print x, renamed_"), None);
        // Neither alone is enough to rename: each of the two guards holds on its own.
        assert_eq!(renamed_let("let x = 1; print x // c"), None);
        assert!(renamed_let("let x = 1; print x").is_some());
    }

    /// `rewrites` offers the rename for KQL and for no other language.
    #[test]
    fn a_let_is_renamed_for_kql_only() {
        let text = "let x = 1; print x";
        let names = |language| -> Vec<&'static str> {
            rewrites(language, text, &[])
                .into_iter()
                .map(|(name, _)| name)
                .collect()
        };
        assert!(names(LanguageId::Kql).contains(&"a let renamed"));
        for language in [LanguageId::Spl, LanguageId::Esql, LanguageId::Eql] {
            assert!(!names(language).contains(&"a let renamed"), "{language:?}");
        }
    }

    #[test]
    fn a_comment_is_a_line_comment_except_in_spl() {
        assert_eq!(comment(LanguageId::Kql, "b"), ("// b".to_string(), true));
        assert_eq!(
            comment(LanguageId::Spl, "b"),
            ("```b```".to_string(), false)
        );
    }

    #[test]
    fn the_comments_are_put_first_and_last() {
        let out = rewrites(LanguageId::Kql, "T", &[]);
        assert_eq!(out[0], ("a comment first", "// note\nT".to_string()));
        assert_eq!(out[1], ("a comment last", "T\n// note".to_string()));
        let out = rewrites(LanguageId::Spl, "a=1", &[]);
        assert_eq!(out[0], ("a comment first", "```note``` a=1".to_string()));
        assert_eq!(out[1], ("a comment last", "a=1\n```note```".to_string()));
    }

    #[test]
    fn whitespace_is_doubled_only_outside_tokens() {
        let text = "a b\nc d";
        let spans = |v: &[(usize, usize)]| -> Vec<ByteSpan> {
            v.iter().map(|&(a, b)| ByteSpan::new(a, b)).collect()
        };
        assert_eq!(
            doubled_gaps(text, &spans(&[(0, 1), (2, 3), (4, 5), (6, 7)])),
            "a  b\n\nc  d"
        );
        // A token that covers the first space, and one that starts on the second.
        assert_eq!(
            doubled_gaps(text, &spans(&[(0, 3), (4, 5), (6, 7)])),
            "a b\n\nc  d"
        );
        assert_eq!(doubled_gaps(text, &spans(&[(1, 2)])), "a b\n\nc  d");
        assert_eq!(doubled_gaps("ab", &[]), "ab");
    }

    #[test]
    fn only_a_kql_text_that_is_one_query_is_one_query() {
        assert!(is_one_query("print 1"));
        assert!(!is_one_query("let x = 1; print x"));
    }

    #[test]
    fn a_kql_query_is_wrapped_whole() {
        assert_eq!(
            parenthesised(LanguageId::Kql, "print 1").as_deref(),
            Some("(print 1\n)")
        );
        assert_eq!(parenthesised(LanguageId::Kql, "print 1; print 2"), None);
        assert_eq!(parenthesised(LanguageId::Kql, ".show tables"), None);
        for text in [
            "",
            "  ",
            "print '1'",
            "print \"1\"",
            "print 1 // c",
            "print `1`",
        ] {
            assert_eq!(parenthesised(LanguageId::Kql, text), None, "{text:?}");
        }
    }

    #[test]
    fn an_implicit_spl_search_is_wrapped_whole() {
        assert_eq!(
            parenthesised(LanguageId::Spl, "a=1 b=2").as_deref(),
            Some("(a=1 b=2\n)")
        );
        for text in ["a=1 | stats count", "a=1 (b=2)", "tstats count", "a=1 [x]"] {
            assert_eq!(parenthesised(LanguageId::Spl, text), None, "{text}");
        }
    }

    #[test]
    fn an_eql_condition_is_wrapped() {
        assert_eq!(
            parenthesised(LanguageId::Eql, "process where x == 1").as_deref(),
            Some("process where (x == 1\n)")
        );
        for text in [
            "process where x == 1 | head 1",
            "sequence by x [process where a]",
            "sample by x [process where a]",
            "process where ",
            "process",
            "any where [x]",
        ] {
            assert_eq!(parenthesised(LanguageId::Eql, text), None, "{text}");
        }
    }

    #[test]
    fn an_esql_condition_with_a_pipe_or_unbalanced_is_not_wrapped() {
        assert_eq!(
            parenthesised(LanguageId::Esql, "FROM a | WHERE x > 1").as_deref(),
            Some("FROM a | WHERE (x > 1\n)")
        );
        assert_eq!(
            parenthesised(LanguageId::Esql, "from a | where x || y"),
            None
        );
        assert_eq!(parenthesised(LanguageId::Esql, "from a | where f(x"), None);
        assert_eq!(parenthesised(LanguageId::Esql, "from a"), None);
        assert_eq!(parenthesised(LanguageId::Cql, "x"), None);
    }

    fn setting() -> Setting {
        Setting {
            platform: "",
            profile: opentide_highlight::Profile::File,
            stack: None,
        }
    }

    /// A rewrite that breaks the query: it adds a dangling pipe.
    fn breaking(_: LanguageId, text: &str, _: &[ByteSpan]) -> Vec<(&'static str, String)> {
        vec![("broken", format!("{text} |"))]
    }

    #[test]
    #[should_panic(
        expected = "metamorphic (broken) on Kql: [same_codes] same_codes: the two answers differ"
    )]
    fn a_rewrite_that_changes_the_codes_fails_the_target() {
        exercise(LanguageId::Kql, "print 1", &setting(), breaking);
    }

    #[test]
    fn the_failure_names_the_query_and_the_rewrite() {
        let failure = catch_unwind(AssertUnwindSafe(|| {
            exercise(LanguageId::Kql, "print 1", &setting(), breaking);
        }))
        .expect_err("the broken rewrite fails");
        let message = failure.downcast_ref::<String>().expect("a String payload");
        assert!(
            message.contains("\n  query: print 1\n  rewritten: print 1 |"),
            "{message}"
        );
    }

    #[test]
    fn only_the_four_languages_are_rewritten() {
        exercise(LanguageId::Cql, "x", &setting(), breaking);
        exercise(LanguageId::Lucene, "x", &setting(), breaking);
    }

    #[test]
    fn a_query_that_does_not_parse_is_not_rewritten() {
        // What an engine recovers to is its own: a parse error skips the rewrites.
        exercise(LanguageId::Kql, "print 1 |", &setting(), breaking);
    }

    #[test]
    fn whitespace_is_doubled_only_where_the_text_has_some() {
        let names = |text| -> Vec<&'static str> {
            rewrites(LanguageId::Kql, text, &[])
                .into_iter()
                .map(|(name, _)| name)
                .collect()
        };
        assert_eq!(
            names("T"),
            ["a comment first", "a comment last", "parentheses added"]
        );
        assert_eq!(
            names("T | take 1"),
            [
                "a comment first",
                "a comment last",
                "whitespace doubled between tokens",
                "parentheses added"
            ]
        );
    }
}
