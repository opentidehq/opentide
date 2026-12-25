//! The ES|QL parser: recursive descent over `opentide-parse`, with a Pratt
//! loop for expressions. It builds the tree `esql.ungram` describes.
//!
//! The lexer reads every word as [`K::WORD`]; ES|QL's keywords are contextual,
//! so a grammar function asks `at_kw` where tree-sitter's lexer asked
//! "which tokens are valid here", and re-kinds the word it takes (`bump_as`).

mod commands;
mod expressions;
mod processing;

use crate::lexer;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Grammar, Input, Parse, Parser, TokenSet, build};
use vstd::prelude::*;

/// The parser's input: `source`'s lexemes, which tile it (`lexer::lex`'s `ensures`).
#[verus_verify]
fn input(source: &str, grammar: Grammar) -> Input<'_> {
    Input::new(source, lexer::lex(source), grammar)
}

/// The toolkit's view of the language. The nesting limit sits above the
/// floor `deep_queries` holds (1,000 parentheses) by the levels a query's own
/// structure adds.
pub const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE, K::COMMENT]),
    max_depth: 1_100,
};

/// Parses `source` into a lossless tree and its syntax errors.
pub fn parse(source: &str) -> Parse {
    let input = input(source, GRAMMAR);
    let mut p = Parser::new(&input);
    source_file(&mut p);
    build(&input, p.finish())
}

/// `SourceFile = SetCommand* Query?`
fn source_file(p: &mut Parser<'_>) {
    let m = p.start();
    while at_kw(p, K::SET_KW) {
        commands::set_command(p);
    }
    if !p.at_eof() {
        commands::query(p);
    }
    if !p.at_eof() {
        p.err_until("expected `|` or the end of the query", TokenSet::EMPTY);
    }
    m.complete(p, K::SOURCE_FILE.raw());
}

/// Whether the lexer read the current token as text that may be a word.
fn is_word(p: &Parser<'_>) -> bool {
    [K::WORD, K::SOURCE_TEXT, K::POLICY_PART, K::COMMAND_WORD]
        .map(K::raw)
        .contains(&p.current())
}

/// Whether the current token is the keyword `kw`, in any case. A miss or a
/// hit adds `kw` to the kinds the next error expects.
fn at_kw(p: &mut Parser<'_>, kw: K) -> bool {
    let _ = p.at(kw.raw());
    is_word(p)
        && kw
            .keyword_text()
            .is_some_and(|w| p.current_text().eq_ignore_ascii_case(w))
}

/// The words a command reserves among its names: Elasticsearch lexes them as its keywords
/// wherever they stand in it, and a field of that name needs backticks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reserved {
    /// None: `KEEP as, with`.
    Nothing,
    /// The sources of `FROM` and `TS`: `metadata`, `with`.
    From,
    /// The target of `LOOKUP JOIN`: `as`, `join` and `using`.
    Join,
    /// `RENAME`: `as`.
    Rename,
    /// `ENRICH`: `with`.
    Enrich,
    /// `CHANGE_POINT`: `on`, `as`, `by`.
    ChangePoint,
    /// `FUSE`: `score`, `key`, `group`, `by`, `with`.
    Fuse,
    /// `MMR`: `on`, `limit`.
    Mmr,
    /// `SET`: `null`, `true`, `false`.
    Set,
}

impl Reserved {
    /// Whether the current token is one of the words.
    fn at(self, p: &Parser<'_>) -> bool {
        let any = |words: &[K]| words.iter().any(|&kw| nth_kw(p, 0, kw));
        match self {
            Self::Nothing => false,
            Self::From => any(&[K::METADATA_KW, K::WITH_KW]),
            Self::Join => {
                nth_kw(p, 0, K::AS_KW)
                    || nth_kw(p, 0, K::JOIN_KW)
                    || p.current_text().eq_ignore_ascii_case("using")
            }
            Self::Rename => nth_kw(p, 0, K::AS_KW),
            Self::Enrich => nth_kw(p, 0, K::WITH_KW),
            Self::ChangePoint => any(&[K::ON_KW, K::AS_KW, K::BY_KW]),
            Self::Fuse => any(&[K::SCORE_KW, K::KEY_KW, K::GROUP_KW, K::BY_KW, K::WITH_KW]),
            Self::Mmr => any(&[K::ON_KW, K::LIMIT_KW]),
            Self::Set => any(&[K::NULL_KW, K::TRUE_KW, K::FALSE_KW]),
        }
    }
}

/// Whether the `n`th token ahead is the keyword `kw` (not recorded as expected).
fn nth_kw(p: &Parser<'_>, n: usize, kw: K) -> bool {
    kw.keyword_text()
        .is_some_and(|w| p.nth_text(n).eq_ignore_ascii_case(w))
        && [K::WORD, K::SOURCE_TEXT, K::POLICY_PART]
            .map(K::raw)
            .contains(&p.nth(n))
}

/// Takes the keyword `kw` between two patterns, if the parser is at it: with a quoted name right
/// after it the word is part of a pattern (``AS`q` ``).
fn eat_kw_alone(p: &mut Parser<'_>, kw: K) -> bool {
    let part = p.nth(1) == K::QUOTED_IDENT.raw() && p.touches(0);
    !part && eat_kw(p, kw)
}

/// Takes the keyword `kw` if the parser is at it.
fn eat_kw(p: &mut Parser<'_>, kw: K) -> bool {
    let found = at_kw(p, kw);
    if found {
        p.bump_as(kw.raw());
    }
    found
}

/// Takes the keyword `kw`, or records `expected `kw``.
fn expect_kw(p: &mut Parser<'_>, kw: K) -> bool {
    let found = eat_kw(p, kw);
    if !found {
        p.error(format!("expected `{}`", kw.keyword_text().unwrap_or("")));
    }
    found
}

/// `item (',' item)*`: it stops where an item takes nothing and no comma follows.
fn comma_list(p: &mut Parser<'_>, mut item: impl FnMut(&mut Parser<'_>)) {
    loop {
        item(p);
        if !p.eat(K::COMMA.raw()) {
            break;
        }
    }
}

/// A node that wraps the current token as `kind`.
fn token_node(p: &mut Parser<'_>, token: K, kind: K) {
    let m = p.start();
    p.bump_as(token.raw());
    m.complete(p, kind.raw());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Lang;
    use opentide_parse::debug_tree;

    fn tree(source: &str) -> (String, usize) {
        let parse = parse(source);
        let errors = parse.errors.len();
        let node = rowan::SyntaxNode::<Lang>::new_root(parse.green);
        assert_eq!(node.to_string(), source, "lossless");
        (debug_tree(&node, |k| format!("{k:?}")), errors)
    }

    fn clean(source: &str) -> String {
        let (tree, errors) = tree(source);
        assert_eq!(errors, 0, "{source}\n{tree}");
        tree
    }

    #[test]
    fn a_pipeline_of_commands_parses_without_errors() {
        for source in [
            "FROM logs-* METADATA _id | WHERE a == 1 AND NOT b IN (1, 2) OR c LIKE \"x*\"",
            "FROM a, b | STATS n = COUNT(*), m = MAX(x) WHERE y > 1 BY h = BUCKET(@timestamp, 1 hour)",
            "ROW a = 1 | EVAL b = a::long + 2 * 3 - -4 | KEEP a*, b.c | SORT b DESC NULLS FIRST | LIMIT 10",
            "FROM a | LOOKUP JOIN idx ON x == y | ENRICH p ON f WITH n = g | RENAME a AS b, c = d",
            "FROM a | FORK (WHERE x | LIMIT 1) (KEEP y) | FUSE RRF | DEDUP",
            "SET a = 1; FROM a | WHERE (x, y) IN (FROM b | KEEP x, y) AND z IS NOT NULL",
            "FROM a | WHERE m : \"q\" AND f(x, {\"k\": [1, 2]}) > ?p AND 5 minutes > 1",
            "FROM a | WEHRE x == 1 | LIMIT 1",
            "PROMQL rate(a[5m]) | LIMIT 1",
            "EXPLAIN (FROM a) | LIMIT 1",
        ] {
            clean(source);
        }
    }

    /// `at_end` is where a command with optional operands stops: at a `|`, at a `)`
    /// that closes a subquery, and at the end of the input.
    #[test]
    fn a_command_with_optional_operands_ends_at_a_pipe_a_paren_or_the_end() {
        for source in [
            "FROM a | STATS",
            "FROM a | STATS | LIMIT 1",
            "FROM a | FORK (STATS) (KEEP x)",
            "FROM a | HIGHLIGHT",
            "FROM a | HIGHLIGHT | LIMIT 1",
            "FROM a | FORK (HIGHLIGHT) (KEEP x)",
            "FROM a | DENSE_VECTOR x",
            "FROM a | DENSE_VECTOR x | LIMIT 1",
        ] {
            clean(source);
        }
    }

    #[test]
    fn operators_bind_as_the_grammar_says() {
        // A chain of `or` is one flat node; `and` binds tighter; arithmetic under comparison.
        let t = clean("ROW x = a or b or c and d == 1 + 2 * 3");
        assert_eq!(t.matches(" OR_EXPRESSION@").count(), 1, "{t}");
        assert_eq!(t.matches(" AND_EXPRESSION@").count(), 1, "{t}");
        assert_eq!(t.matches("BINARY_EXPRESSION@").count(), 2, "{t}");
        assert_eq!(t.matches("COMPARISON@").count(), 1, "{t}");
    }

    #[test]
    fn broken_queries_have_errors_and_stay_lossless() {
        for source in [
            "FROM",
            "FROM a | WHERE",
            "FROM a | WHERE (a == 1",
            "FROM a | LIMIT",
            "FROM a | KEEP",
            "FROM a | EVAL f(",
            "FROM a | | LIMIT 1",
            "FROM a | STATS x = ",
            "ROW a = [1, 2",
            "PROMQL (rate(x)",
            "FROM a | WHERE (a, b) IN (1, 2)",
            "FROM a | WHERE a == == 1",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
    }

    /// Every query here is rejected by Elastic's reference ES|QL parser (run by hand with
    /// `scripts/engine/oracles/elastic/esql.cjs`). The old engine rejected them
    /// too, except `LIMIT 1 LIKE`, `LIMIT 5WITH`, `LIMIT 10 not BY x`,
    /// `x > 1 on`, `EVAL x = 5 where` and `LIMIT 10 or BY x`: tree-sitter lexed
    /// by parser state and read the reserved word as the unit of the number.
    #[test]
    fn what_elasticsearch_rejects_is_an_error() {
        for source in [
            // A map starts with `{`.
            "FROM a | DENSE_VECTOR embedding = title WITH == \"inference_id\": \"e5\" }",
            "FROM a | USER_AGENT x = y WITH \"k\": 1 }",
            "FROM a | RERANK \"q\" ON t WITH 5",
            "FROM a | FUSE WITH 1",
            "FROM a | MMR ON f LIMIT 3 WITH 1",
            "FROM a | HIGHLIGHT WITH 1",
            // `AS` takes a qualifier (#1641).
            "FROM a | LOOKUP JOIN t AS ON x",
            "FROM a | LOOKUP JOIN t AS AS ON x",
            // `not` is a keyword only where a boolean expression starts.
            "FROM a | WHERE b == not 2",
            "FROM a | WHERE x > not NOW()",
            "FROM a | WHERE x IN (not a)",
            // A tuple is the left of an `in`, and nothing else.
            "FROM a | WHERE x * (b, c) IN (\"a\", \"b\")",
            "FROM a | WHERE (b, c) + 1 IN (FROM d)",
            "FROM a | WHERE (b, c) AND x",
            // A reserved word is never a unit.
            "FROM a | LIMIT 1 LIKE",
            "FROM a | LIMIT 5WITH",
            "FROM a | LIMIT 10 not BY x",
            "FROM a | WHERE x > 1 on",
            "FROM a | EVAL x = 5 where",
            "FROM a | LIMIT 10 or BY x",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
    }

    /// Accepted by Elastic's reference ES|QL parser, and by the old engine.
    #[test]
    fn a_parameter_names_an_assignment_and_a_word_is_a_unit() {
        for source in [
            "ROW ?p = 1",
            "FROM a | EVAL ?p = 1",
            "FROM a | EVAL ??p = 1",
            "FROM a | STATS ?p = COUNT(*)",
            "FROM a | EVAL x = 5 foo",
            "FROM a | EVAL x = 5 from",
            "FROM a | LIMIT 10 BY x",
            "FROM a | WHERE x > 1 AND y",
        ] {
            let t = clean(source);
            assert!(!t.contains("ERROR@"), "{source}\n{t}");
        }
        let t = clean("ROW ?p = 1");
        assert!(t.contains("QUALIFIED_NAME@4..6"), "{t}");
    }

    /// The cast of a primary expression (the pattern of `LIKE`, the input of
    /// `GROK`, `DISSECT` and the extract commands) names a `TypeName`, as any
    /// other cast does, and a missing type is an error: the old engine said
    /// `missing identifier` and coloured the type `type`.
    #[test]
    fn the_cast_of_a_primary_names_a_type() {
        for source in [
            "FROM a | WHERE x LIKE \"a\"::keyword::text",
            "FROM a | GROK x::keyword \"%{WORD:a}\"",
            "FROM a | DISSECT a.b::keyword \"%{x}\"",
        ] {
            let t = clean(source);
            assert_eq!(
                t.matches("TYPE_NAME@").count(),
                t.matches("INLINE_CAST@").count(),
                "{source}\n{t}"
            );
        }
        for source in [
            "FROM a | WHERE x LIKE \"a\"::",
            "FROM a | WHERE x LIKE \"a\"::\"b\"",
            "FROM a | URI_PARTS p = x::",
            "FROM a | GROK x:: \"%{a}\"",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
        // The pipe after a missing type is the pipeline's, not a type name.
        let (t, _) = tree("FROM a | WHERE x LIKE \"a\"::| LIMIT 1");
        assert!(t.contains("LIMIT_COMMAND@"), "{t}");
    }

    /// #4860: `as` is a keyword wherever it stands in `RENAME`, `with` in `ENRICH`, and `on`
    /// is no policy's name. Every verdict here is Kibana's parser package 4.33.0's.
    #[test]
    fn the_keyword_of_a_command_is_no_name_in_it() {
        for command in [
            "RENAME a AS `as`",
            "RENAME as* AS b",
            "RENAME a AS with, on AS b",
            "KEEP as, with",
            "DROP as",
            "ENRICH p ON on",
            "ENRICH p ON as WITH as = on",
            "ENRICH p ON a WITH `with`, with*",
            "ENRICH on:p ON a",
            "ENRICH \"on\" ON a",
        ] {
            clean(&format!("FROM i | {command}"));
        }
        for command in [
            "RENAME a AS as",
            "RENAME as AS b",
            "RENAME a = AS",
            "RENAME a.as AS b",
            "RENAME as.b AS c",
            "RENAME a AS b, As AS c",
            "ENRICH p ON with",
            "ENRICH p ON a WITH with",
            "ENRICH p ON a WITH b = with",
            "ENRICH p ON a WITH b.WITH",
            "ENRICH ON a",
        ] {
            let (tree, errors) = tree(&format!("FROM i | {command}"));
            assert!(errors > 0, "{command}\n{tree}");
        }
    }

    /// #5221: every verdict here is that of Elastic's reference ES|QL parser.
    #[test]
    fn elastic_accepts_these() {
        for command in [
            "WHERE a : -1",
            "WHERE a : + 1.5 OR b : -1 minutes",
            "WHERE match(a, \"s\", {\"boost\": -1, \"b\": {\"c\": +2}})",
            "KEEP `my-field`*, a.*`b`c, a`b`",
            "RENAME a`b` AS c, as`x` AS `as`",
            "ENRICH p ON a`b` WITH x`y` = z*`w`, with*",
            "EVAL x = a::`long`",
            "MV_EXPAND first",
            "CHANGE_POINT with ON null AS `on`, first BY a, ?p",
            "ENRICH _any:with ON a",
            "ENRICH _any:on ON on WITH b",
            "ENRICH on:p WITH b",
            "LOOKUP JOIN a:b ON x",
            "LOOKUP JOIN metadata ON x",
            "WHERE x IN ([1, -2.5], [true, false], [\"a\", \"b\"])",
            "WHERE (a == 1, (b OR c)) IN (FROM d)",
            "HIGHLIGHT ON limit, `x`*, x*y z, * *, ?p.a*b",
            "HIGHLIGHT tag = \"b\" ON a* WITH {}",
            "HIGHLIGHT tag = \"b\" \"q\" ON a.b*",
            "DENSE_VECTOR",
            "DENSE_VECTOR x = ",
            "DENSE_VECTOR \"s\" WITH {}",
            "DENSE_VECTOR `x` = \"s\"",
            "DENSE_VECTOR s = \"_v\" ON a, b.c",
            "DENSE_VECTOR x = ?p, a.b",
            "MMR a ON b LIMIT 10 WITH {}",
            "MMR with ON null LIMIT 10",
            "DISSECT a \"b\" `null` = 1, c = \"d\"",
            "FUSE `rrf` KEY BY a",
            "WHERE a == ??p AND ??p.b LIKE ??p AND ??f(a)",
            "FUSE on SCORE BY null.first KEY BY ?p, `key`",
        ] {
            clean(&format!("FROM i | {command}"));
        }
        for source in [
            "FROM metadata*, \"metadata\", metadata-x METADATA _id, _index",
            "SET `null` = 1; SET on = 2; SET set = {}; FROM a",
            "PROMQL ()",
            "PROMQL \"x\" | LIMIT 1",
        ] {
            clean(source);
        }
    }

    /// #5221: every verdict here is that of Elastic's reference ES|QL parser.
    #[test]
    fn elastic_refuses_these() {
        for command in [
            "WHERE a : -\"s\"",
            "WHERE a : --1",
            "WHERE f({\"a\": -true})",
            "KEEP a `b`",
            "KEEP a ?p",
            "KEEP a?p",
            "RENAME as `x` AS b",
            "EVAL x = a::\"long\"",
            "ENRICH with",
            "ENRICH with ON a",
            "ENRICH _any: p",
            "ENRICH _any :p",
            "ENRICH _any/**/:p",
            "ENRICH _any:",
            "ENRICH _any:| LIMIT 1",
            "ENRICH a:b:c",
            "CHANGE_POINT ?p",
            "CHANGE_POINT a.?p",
            "CHANGE_POINT a.by",
            "CHANGE_POINT a ON as",
            "CHANGE_POINT a AS b, on",
            "LOOKUP JOIN ON a",
            "LOOKUP JOIN as ON a",
            "LOOKUP JOIN using ON a",
            "LOOKUP JOIN join ON a",
            "LOOKUP JOIN a join ON a",
            "LOOKUP JOIN a:as ON a",
            "LOOKUP JOIN a::data ON x",
            "WHERE x IN ([1, \"s\"])",
            "WHERE x IN ([true, 1])",
            "WHERE x IN ([\"s\", \"t\", false])",
            "WHERE (a OR b, c) IN (FROM d)",
            "WHERE (NOT a, c) IN (FROM d)",
            "WHERE (a IS NULL, c) IN (FROM d)",
            "HIGHLIGHT ON on",
            "HIGHLIGHT ON a, with",
            "HIGHLIGHT ON a.first",
            "HIGHLIGHT ON a*5",
            "HIGHLIGHT ON , *",
            "HIGHLIGHT ON .*",
            "HIGHLIGHT ON 1*",
            "FUSE by",
            "FUSE WITH {} KEY BY a",
            "FUSE KEY BY score",
            "FUSE KEY BY a, b.with",
            "FUSE GROUP BY by",
            "HIGHLIGHT ON a b",
            "HIGHLIGHT ON a`b`",
            "HIGHLIGHT tag = b",
            "DENSE_VECTOR 1",
            "DENSE_VECTOR (x)",
            "DENSE_VECTOR a, \"s\"",
            "DENSE_VECTOR \"s\", \"s\"",
            "DENSE_VECTOR a::keyword",
            "DENSE_VECTOR \"s\" ON a",
            "DENSE_VECTOR s.t = \"_v\" ON a",
            "RENAME a AS`q`b",
            "ENRICH p ON a WITH`q`n = b",
            "LIMIT ??p",
            "WHERE a : ??p",
            "WHERE f({\"k\": ??p})",
            "WHERE a RLIKE (\"a\", ??p)",
            "RERANK ??p ON a",
            "MMR ON a LIMIT 1 minutes",
            "MMR ON a LIMIT ?p",
            "MMR ON a LIMIT 1.5",
            "MMR ON a LIMIT",
            "MMR ON limit LIMIT 1",
            "MMR ON a.on LIMIT 1",
            "MMR limit ON a LIMIT 1",
            "COMPLETION a WITH null",
        ] {
            let (tree, errors) = tree(&format!("FROM i | {command}"));
            assert!(errors > 0, "{command}\n{tree}");
        }
        for source in [
            "FROM metadata",
            "FROM metadata METADATA _id",
            "FROM a, METADATA _id",
            "FROM a:metadata",
            "FROM with",
            "FROM a:with",
            "TS a METADATA with",
            "FROM a METADATA metadata",
            "TS a METADATA _id, Metadata",
            "PROMQL",
            "SET null = 1; FROM a",
            "SET a.b = 1; FROM a",
            "PROMQL | LIMIT 1",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
    }

    /// Elasticsearch's builder refuses what its grammar takes: a suffix with no field.
    #[test]
    fn a_suffix_needs_a_field() {
        assert!(tree("FROM i | DENSE_VECTOR s = \"_v\" ON").1 > 0);
    }

    /// `` `a`b* `` is one pattern of two tokens.
    #[test]
    fn a_quoted_name_and_a_star_are_one_pattern() {
        let t = clean("FROM i | KEEP `a`b*, c");
        assert_eq!(t.matches(" ID_PATTERN@").count(), 2, "{t}");
        assert!(!t.contains("QUOTED_IDENTIFIER@"), "{t}");
    }

    #[test]
    fn nesting_past_the_limit_is_one_diagnostic() {
        let deep = format!("ROW x = {}1{}", "(".repeat(2_000), ")".repeat(2_000));
        let (_, errors) = tree(&deep);
        assert_eq!(errors, 1);
        let ok = format!("ROW x = {}1{}", "(".repeat(1_000), ")".repeat(1_000));
        clean(&ok);
        let chain = format!("ROW x = {}", vec!["a == 1"; 20_000].join(" OR "));
        clean(&chain);
    }
}
