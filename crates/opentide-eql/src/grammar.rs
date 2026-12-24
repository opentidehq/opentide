//! EQL's grammar, as the specification the parser is proved equal to: each
//! rule is a reader, from where it starts to where it ends (`None` when the
//! tokens there are not one). It restates Elasticsearch's `EqlBase.g4` with
//! its precedence written out, one level per operator (`expr`).
//!
//! It is read by a proof run alone. The rules read significant tokens, their
//! keywords told apart: `tokens` of the source's `lexemes_of`. A rule goes on
//! after another only where that one read a token, which the guards `ahead`
//! say to Verus, so that the rules terminate. They refuse nothing: only a rule
//! that may be empty ends where it starts, and no guard follows one.

use crate::parser::{ADDITIVE, AND, COMPARISON, MULTIPLICATIVE, OR, UNARY};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Lexeme, Tok, tokens_in};
use vstd::prelude::*;

verus! {

/// Whether token `i` is a `kind`: past the last, none is.
pub open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// Whether token `i` is the word `word`, which ends in `~`: the lexer keeps
/// it a `TILDE_WORD`, whether it is an operator or a function's name.
pub open spec fn is_tilde(t: Seq<Tok>, i: int, word: Seq<char>) -> bool {
    on(t, i, K::TILDE_WORD) && t[i].text == word
}

/// Whether a rule from `i` to `end` read a token.
pub open spec fn ahead(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
}

/// The kinds no rule sees: white space, comments, and the end's own kind.
pub open spec fn unread() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::WHITESPACE.code() || k == K::LINE_COMMENT.code() || k == K::BLOCK_COMMENT.code()
                || k == K::EOF.code(),
    )
}

/// The tokens a parse of `source`, cut into `lexemes`, reads.
pub open spec fn tokens(source: Seq<char>, lexemes: Seq<Lexeme>) -> Seq<Tok> {
    tokens_in(source, lexemes, unread())
}

/// How many tokens are left at `i`.
pub open spec fn left(t: Seq<Tok>, i: int) -> nat {
    if 0 <= i <= t.len() {
        (t.len() - i) as nat
    } else {
        0
    }
}

// ---- Queries
/// `source: (query ("|" WORD list?)*)?`: whether the grammar accepts `t`. An
/// empty query is the caller's to report, not the grammar's.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    t.len() == 0 || match query(t, 0) {
        Some(e) => pipes(t, e),
        None => false,
    }
}

/// `("|" WORD list?)*`, up to the end.
pub open spec fn pipes(t: Seq<Tok>, i: int) -> bool
    decreases left(t, i),
{
    i == t.len() || on(t, i, K::PIPE) && on(t, i + 1, K::WORD) && if i + 2 == t.len() || on(
        t,
        i + 2,
        K::PIPE,
    ) {
        pipes(t, i + 2)
    } else {
        match list(t, i + 2) {
            Some(e) => ahead(t, i, e) && pipes(t, e),
            None => false,
        }
    }
}

/// `query: sequence | sample | join | event_filter`.
pub open spec fn query(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::SEQUENCE_KW) {
        sequence(t, i + 1)
    } else if on(t, i, K::SAMPLE_KW) {
        sample(t, i + 1)
    } else if on(t, i, K::JOIN_KW) {
        join(t, i + 1)
    } else {
        event_filter(t, i)
    }
}

/// `sequence: "sequence" (keys params? | params keys?)? terms until?`, after
/// its keyword.
pub open spec fn sequence(t: Seq<Tok>, i: int) -> Option<int> {
    match sequence_head(t, i) {
        Some(e) => match terms(t, e, true) {
            Some(f) => until(t, f, true),
            None => None,
        },
        None => None,
    }
}

/// `(keys params? | params keys?)?`.
pub open spec fn sequence_head(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::BY_KW) {
        match keys(t, i) {
            Some(e) => params(t, e),
            None => None,
        }
    } else {
        match params(t, i) {
            Some(e) => keys(t, e),
            None => None,
        }
    }
}

/// `params: ("with" "maxspan" "=" NUMBER WORD?)?`.
pub open spec fn params(t: Seq<Tok>, i: int) -> Option<int> {
    if !on(t, i, K::WITH_KW) {
        Some(i)
    } else if on(t, i + 1, K::MAXSPAN_KW) && on(t, i + 2, K::EQ) && on(t, i + 3, K::NUMBER_TOKEN) {
        Some(
            if on(t, i + 4, K::WORD) {
                i + 5
            } else {
                i + 4
            },
        )
    } else {
        None
    }
}

/// `sample: "sample" keys terms`, after its keyword.
pub open spec fn sample(t: Seq<Tok>, i: int) -> Option<int> {
    match keys(t, i) {
        Some(e) => terms(t, e, false),
        None => None,
    }
}

/// `join: "join" keys term terms until?`, after its keyword.
pub open spec fn join(t: Seq<Tok>, i: int) -> Option<int> {
    match keys(t, i) {
        Some(e) => match term(t, e, false) {
            Some(f) => match terms(t, f, false) {
                Some(g) => until(t, g, false),
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

/// `until: ("until" term)?`.
pub open spec fn until(t: Seq<Tok>, i: int, sequence: bool) -> Option<int> {
    if on(t, i, K::UNTIL_KW) {
        term(t, i + 1, sequence)
    } else {
        Some(i)
    }
}

/// `keys: ("by" list)?`.
pub open spec fn keys(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::BY_KW) {
        list(t, i + 1)
    } else {
        Some(i)
    }
}

/// `terms: term+`.
pub open spec fn terms(t: Seq<Tok>, i: int, sequence: bool) -> Option<int>
    decreases left(t, i),
{
    match term(t, i, sequence) {
        Some(e) => if ahead(t, i, e) && opens(t, e) {
            terms(t, e, sequence)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `term: subquery keys`, and in a sequence `("with" WORD "=" NUMBER)?`.
pub open spec fn term(t: Seq<Tok>, i: int, sequence: bool) -> Option<int> {
    match subquery(t, i) {
        Some(e) => match keys(t, e) {
            Some(f) => if !sequence || !on(t, f, K::WITH_KW) {
                Some(f)
            } else if on(t, f + 1, K::WORD) && on(t, f + 2, K::EQ) && on(
                t,
                f + 3,
                K::NUMBER_TOKEN,
            ) {
                Some(f + 4)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// Whether token `i` opens a subquery: `"[" | "!["`.
pub open spec fn opens(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_BRACK) || on(t, i, K::BANG_L_BRACK)
}

/// `subquery: ("[" | "![") event_filter "]"`.
pub open spec fn subquery(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if opens(t, i) {
        then(t, event_filter(t, i + 1), K::R_BRACK)
    } else {
        None
    }
}

/// `event_filter: ("any" | WORD | STRING) "where" expr`.
pub open spec fn event_filter(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if (on(t, i, K::ANY_KW) || on(t, i, K::WORD) || on(t, i, K::STRING_TOKEN)) && on(
        t,
        i + 1,
        K::WHERE_KW,
    ) {
        expr(t, i + 2, OR as int)
    } else {
        None
    }
}

/// A rule that ended at `end`, then a `kind`.
pub open spec fn then(t: Seq<Tok>, end: Option<int>, kind: K) -> Option<int> {
    match end {
        Some(e) => if on(t, e, kind) {
            Some(e + 1)
        } else {
            None
        },
        None => None,
    }
}

// ---- Expressions
/// The level of the binary operator at token `i`; 0 for no operator.
pub open spec fn operator(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::OR_KW) {
        OR as int
    } else if on(t, i, K::AND_KW) {
        AND as int
    } else if on(t, i, K::EQ_EQ) || on(t, i, K::NOT_EQ) || on(t, i, K::LT) || on(t, i, K::LT_EQ)
        || on(t, i, K::GT) || on(t, i, K::GT_EQ) {
        COMPARISON as int
    } else if sign(t, i) {
        ADDITIVE as int
    } else if on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT) {
        MULTIPLICATIVE as int
    } else {
        0
    }
}

/// Whether token `i` is `"+" | "-"`.
pub open spec fn sign(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::PLUS) || on(t, i, K::MINUS)
}

/// Whether token `i` starts a `not` or a lineage (`child of [...]`).
pub open spec fn prefixed(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::NOT_KW) || on(t, i, K::WORD) && on(t, i + 1, K::OF_KW)
}

/// An expression whose operators are all at `level` or tighter:
///
/// - `or: and ("or" and)*`, and so `and`, `+ -` and `* / %`;
/// - `not: "not" not | WORD "of" subquery | comparison`;
/// - `comparison: additive (COMPARISON_OP additive)?`: not associative;
/// - `sign: ("+" | "-") sign | primary predicate?`.
///
/// The levels are the parser's constants. Between `AND` and `COMPARISON` is the
/// level of `not`, which is `COMPARISON`'s rule too: a `not` stands wherever a
/// comparison does, and is no operand of one.
pub open spec fn expr(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 20 - level,
    when OR <= level <= UNARY
{
    if AND < level <= COMPARISON {
        if on(t, i, K::NOT_KW) {
            expr(t, i + 1, COMPARISON as int)
        } else if prefixed(t, i) {
            subquery(t, i + 2)
        } else {
            match expr(t, i, ADDITIVE as int) {
                Some(e) => if ahead(t, i, e) {
                    comparison(t, e)
                } else {
                    None
                },
                None => None,
            }
        }
    } else if level < UNARY {
        match expr(t, i, level + 1) {
            Some(e) => if ahead(t, i, e) {
                run(t, e, level)
            } else {
                None
            },
            None => None,
        }
    } else if sign(t, i) {
        expr(t, i + 1, UNARY as int)
    } else {
        match primary(t, i) {
            Some(e) => if ahead(t, i, e) {
                predicate(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `(OPERATOR operand)*` after a first operand, the operators of `level`.
pub open spec fn run(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 0nat,
    when OR <= level < UNARY
{
    if operator(t, i) == level {
        match expr(t, i + 1, level + 1) {
            Some(e) => if ahead(t, i, e) {
                run(t, e, level)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `(COMPARISON_OP additive)?` after the left side.
pub open spec fn comparison(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if operator(t, i) == COMPARISON {
        match expr(t, i + 1, ADDITIVE as int) {
            Some(e) => if ahead(t, i, e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `list: expr ("," expr)*`.
pub open spec fn list(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    match expr(t, i, OR as int) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            list(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `constant: "null" | "true" | "false" | NUMBER | STRING`.
pub open spec fn constant(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::NULL_KW) || on(t, i, K::TRUE_KW) || on(t, i, K::FALSE_KW) || on(
        t,
        i,
        K::NUMBER_TOKEN,
    ) || on(t, i, K::STRING_TOKEN)
}

/// `constants: constant ("," constant)*`.
pub open spec fn constants(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !constant(t, i) {
        None
    } else if on(t, i + 1, K::COMMA) {
        constants(t, i + 2)
    } else {
        Some(i + 1)
    }
}

/// Whether token `i` is a function's name: a word, or one that ends in `~`
/// and is none of the operators `in~`, `like~` and `regex~`.
pub open spec fn callee(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::WORD) || on(t, i, K::TILDE_WORD) && !within(t, i) && !patterned(t, i)
}

/// `primary: constant | "(" expr ")" | callee "(" list? ")" | field`.
pub open spec fn primary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if constant(t, i) {
        Some(i + 1)
    } else if on(t, i, K::L_PAREN) {
        then(t, expr(t, i + 1, OR as int), K::R_PAREN)
    } else if callee(t, i) && on(t, i + 1, K::L_PAREN) {
        if on(t, i + 2, K::R_PAREN) {
            Some(i + 3)
        } else {
            then(t, list(t, i + 2), K::R_PAREN)
        }
    } else {
        field(t, i)
    }
}

/// `field: "?"? name ("." name | INDEX)*`.
pub open spec fn field(t: Seq<Tok>, i: int) -> Option<int> {
    let i = if on(t, i, K::QUESTION) {
        i + 1
    } else {
        i
    };
    if name(t, i) {
        path(t, i + 1)
    } else {
        None
    }
}

/// `name: WORD | QUOTED_IDENT`.
pub open spec fn name(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::WORD) || on(t, i, K::QUOTED_IDENT_TOKEN)
}

/// `("." name | INDEX)*`.
pub open spec fn path(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::DOT) {
        if name(t, i + 1) {
            path(t, i + 2)
        } else {
            None
        }
    } else if on(t, i, K::INDEX_TOKEN) {
        path(t, i + 1)
    } else {
        Some(i)
    }
}

/// `predicate: "not"? ("in" | "in~") "(" list ")"
///           | (":" | "like" | "like~" | "regex" | "regex~") (constant | "(" constants ")")`,
/// after its subject; nothing when no operator is there.
pub open spec fn predicate(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    let op = if on(t, i, K::NOT_KW) && within(t, i + 1) {
        i + 1
    } else {
        i
    };
    if within(t, op) {
        if on(t, op + 1, K::L_PAREN) {
            then(t, list(t, op + 2), K::R_PAREN)
        } else {
            None
        }
    } else if !patterned(t, op) {
        Some(i)
    } else if on(t, op + 1, K::L_PAREN) {
        then(t, constants(t, op + 2), K::R_PAREN)
    } else if constant(t, op + 1) {
        Some(op + 2)
    } else {
        None
    }
}

/// Whether token `i` is `"in" | "in~"`.
pub open spec fn within(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IN_KW) || is_tilde(t, i, "in~"@)
}

/// Whether token `i` is `":" | "like" | "like~" | "regex" | "regex~"`.
pub open spec fn patterned(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::COLON) || on(t, i, K::LIKE_KW) || on(t, i, K::REGEX_KW) || is_tilde(t, i, "like~"@)
        || is_tilde(t, i, "regex~"@)
}

// ---- The levels, climbed as the parser does
/// What may follow an operand of level `level + 1`, at `level` itself.
pub open spec fn tail(t: Seq<Tok>, i: int, level: int) -> Option<int> {
    if AND < level < COMPARISON {
        Some(i)
    } else if level == COMPARISON {
        comparison(t, i)
    } else {
        run(t, i, level)
    }
}

/// What may follow an operand of level `ceiling + 1` in an expression of level
/// `level`: each level's operators, from the tightest.
pub open spec fn rest(t: Seq<Tok>, i: int, level: int, ceiling: int) -> Option<int>
    decreases ceiling,
{
    if ceiling < level || ceiling < OR {
        Some(i)
    } else {
        match tail(t, i, ceiling) {
            Some(e) => rest(t, e, level, ceiling - 1),
            None => None,
        }
    }
}

/// The operators of a level go on, never back.
pub proof fn lemma_tail_ahead(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level < UNARY,
        0 <= i <= t.len(),
    ensures
        tail(t, i, level) matches Some(e) ==> i <= e <= t.len(),
    decreases left(t, i),
{
    if !(AND < level <= COMPARISON) && operator(t, i) == level {
        if let Some(e) = expr(t, i + 1, level + 1) {
            if ahead(t, i, e) {
                lemma_tail_ahead(t, e, level);
            }
        }
    }
}

/// An expression is its tightest part and what may follow it.
pub proof fn lemma_climb(t: Seq<Tok>, i: int, level: int, ceiling: int)
    requires
        OR <= level <= UNARY,
        level - 1 <= ceiling < UNARY,
        level <= COMPARISON && ceiling > AND ==> !prefixed(t, i),
        0 <= i,
        expr(t, i, ceiling + 1) matches Some(e) ==> ahead(t, i, e),
    ensures
        expr(t, i, level) == match expr(t, i, ceiling + 1) {
            Some(e) => rest(t, e, level, ceiling),
            None => None,
        },
    decreases ceiling,
{
    if ceiling >= level {
        if let Some(e) = expr(t, i, ceiling + 1) {
            lemma_tail_ahead(t, e, ceiling);
        }
        assert(expr(t, i, ceiling) == match expr(t, i, ceiling + 1) {
            Some(e) => tail(t, e, ceiling),
            None => None,
        });
        lemma_climb(t, i, level, ceiling - 1);
    }
}

/// What an expression of `level` at `i` starts with, before any binary
/// operator: a `not` or a lineage where one may stand, or an operand.
pub open spec fn tightest(t: Seq<Tok>, i: int, level: int) -> Option<int> {
    if level <= COMPARISON && prefixed(t, i) {
        expr(t, i, COMPARISON as int)
    } else {
        expr(t, i, UNARY as int)
    }
}

/// An expression is [`tightest`], and what may follow it.
pub proof fn lemma_tightest(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level <= UNARY,
        0 <= i,
        tightest(t, i, level) matches Some(e) ==> ahead(t, i, e),
    ensures
        expr(t, i, level) == match tightest(t, i, level) {
            Some(e) => rest(
                t,
                e,
                level,
                if level <= COMPARISON && prefixed(t, i) {
                    AND as int
                } else {
                    MULTIPLICATIVE as int
                },
            ),
            None => None,
        },
{
    if level > COMPARISON || !prefixed(t, i) {
        lemma_climb(t, i, level, MULTIPLICATIVE as int);
    } else if level < COMPARISON {
        lemma_climb(t, i, level, AND as int);
    }
}

/// No operator of the levels from `level` to `ceiling`: the expression ends,
/// and a level with none is passed over.
pub proof fn lemma_rest_skip(t: Seq<Tok>, i: int, level: int, ceiling: int, next: int)
    requires
        OR <= level,
        next <= ceiling < UNARY,
        operator(t, i) <= next || operator(t, i) > ceiling,
    ensures
        rest(t, i, level, ceiling) == rest(t, i, level, next),
    decreases ceiling - next,
{
    if ceiling > next && ceiling >= level {
        lemma_rest_skip(t, i, level, ceiling - 1, next);
    }
}

/// Whether token `i` may start an expression.
pub open spec fn starts(t: Seq<Tok>, i: int) -> bool {
    prefixed(t, i) || sign(t, i) || constant(t, i) || name(t, i) || on(t, i, K::L_PAREN) || on(
        t,
        i,
        K::TILDE_WORD,
    ) || on(t, i, K::QUESTION)
}

/// No expression starts at another token.
pub proof fn lemma_start(t: Seq<Tok>, i: int)
    requires
        0 <= i,
    ensures
        !starts(t, i) ==> list(t, i) is None,
{
    if !starts(t, i) {
        assert(primary(t, i) is None);
        assert(expr(t, i, UNARY as int) is None);
        lemma_climb(t, i, OR as int, MULTIPLICATIVE as int);
    }
}

} // verus!
