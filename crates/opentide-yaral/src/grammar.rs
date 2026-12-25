//! YARA-L's grammar, as the specification the parser is proved equal to: each
//! rule is a reader, from where it starts to where it ends (`None` when the
//! tokens there are not one). It restates `yaral.ungram` with its precedence
//! written out, one level per operator (`expr`); yara-l-1.0 says what each
//! form is and which of Google's pages has it.
//!
//! It is read by a proof run alone. The rules read significant tokens: `tokens`
//! of the source's `lexemes_of`. A rule goes on after another only where that
//! one read a token, which the guards `ahead` say to Verus, so that the rules
//! terminate. They refuse nothing: only a rule that may be empty ends where it
//! starts, and no guard follows one.

use crate::parser::{ADDITIVE, AND, COMPARISON, MULTIPLICATIVE, OR, UNARY};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Lexeme, Tok, tokens_in};
use vstd::prelude::*;

verus! {

/// Whether token `i` is a `kind`: past the last, none is.
pub open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// `c`, in lower case when it is an ASCII letter.
pub open spec fn lower(c: char) -> char {
    if 'A' <= c <= 'Z' {
        ((c as u8) + 32) as char
    } else {
        c
    }
}

/// Whether `text` is `word`, in any case.
#[verifier::opaque]
pub open spec fn is(text: Seq<char>, word: Seq<char>) -> bool {
    text.map_values(|c: char| lower(c)) == word.map_values(|c: char| lower(c))
}

/// Whether token `i` is the name `word`, in any case: the lexer reads a word
/// that is a keyword only in some places as an `IDENT`.
pub open spec fn word(t: Seq<Tok>, i: int, word: Seq<char>) -> bool {
    on(t, i, K::IDENT) && is(t[i].text, word)
}

/// Whether `k` is the kind of a name or of a reserved word.
pub open spec fn wordy(k: u16) -> bool {
    k == K::IDENT.code() || k <= K::WINDOW_END_KW.code()
}

/// Whether a rule from `i` to `end` read a token.
pub open spec fn ahead(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
}

/// The kinds no rule sees: white space, comments, and the end's own kind.
pub open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::WHITESPACE.code() || k == K::COMMENT.code() || k == K::EOF.code())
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

// ---- Rules and searches
/// `file: rule+ | search`: whether the grammar accepts `t`. An empty text is
/// the caller's to report, not the grammar's.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    t.len() == 0 || if on(t, 0, K::RULE_KW) {
        rules(t, 0)
    } else {
        search(t, 0)
    }
}

/// `rule*`, up to the end.
pub open spec fn rules(t: Seq<Tok>, i: int) -> bool
    decreases left(t, i),
{
    i == t.len() || on(t, i, K::RULE_KW) && match rule(t, i) {
        Some(e) => ahead(t, i, e) && rules(t, e),
        None => false,
    }
}

/// `rule: "rule" WORD "{" section* "}"`, the name any word, reserved or not.
pub open spec fn rule(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::RULE_KW) && a_word(t, i + 1) && on(t, i + 2, K::L_BRACE) {
        then(t, sections(t, i + 3), K::R_BRACE)
    } else {
        None
    }
}

/// `search: stage* body`, up to the end, the body not empty.
pub open spec fn search(t: Seq<Tok>, i: int) -> bool
    decreases left(t, i),
{
    if on(t, i, K::STAGE_KW) {
        match stage(t, i) {
            Some(e) => ahead(t, i, e) && search(t, e),
            None => false,
        }
    } else {
        (starts(t, i) || label(t, i)) && body(t, i) == Some(t.len() as int)
    }
}

/// `stage: "stage" IDENT "{" body "}"`.
pub open spec fn stage(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::STAGE_KW) && on(t, i + 1, K::IDENT) && on(t, i + 2, K::L_BRACE) {
        then(t, body(t, i + 3), K::R_BRACE)
    } else {
        None
    }
}

/// `body: statement* section*`: the events of a search need no label.
pub open spec fn body(t: Seq<Tok>, i: int) -> Option<int> {
    match statements(t, i) {
        Some(e) => sections(t, e),
        None => None,
    }
}

/// Whether token `i` is a word: a name, or a reserved word.
pub open spec fn a_word(t: Seq<Tok>, i: int) -> bool {
    0 <= i < t.len() && wordy(t[i].kind.0)
}

// ---- Sections
/// Whether token `i` is the label of a section.
pub open spec fn label(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::META_KW) || on(t, i, K::SETUP_KW) || on(t, i, K::EVENTS_KW) || on(t, i, K::MATCH_KW)
        || on(t, i, K::OUTCOME_KW) || on(t, i, K::CONDITION_KW) || on(t, i, K::OPTIONS_KW) || on(
        t,
        i,
        K::EXPORT_KW,
    ) || on(t, i, K::DEDUP_KW) || on(t, i, K::ORDER_KW) || on(t, i, K::LIMIT_KW) || on(
        t,
        i,
        K::SELECT_KW,
    ) || on(t, i, K::UNSELECT_KW)
}

/// `section*`, in any order: the checker reports the order.
pub open spec fn sections(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if label(t, i) {
        match section(t, i) {
            Some(e) => if ahead(t, i, e) {
                sections(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `section: LABEL ":" content`, at its label, which says what it holds.
pub open spec fn section(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i + 1, K::COLON) {
        content(t, i, i + 2)
    } else {
        None
    }
}

/// What the section whose label is token `l` holds, from `i`.
pub open spec fn content(t: Seq<Tok>, l: int, i: int) -> Option<int> {
    if on(t, l, K::META_KW) {
        meta(t, i)
    } else if on(t, l, K::OPTIONS_KW) {
        options(t, i)
    } else if on(t, l, K::SETUP_KW) {
        setup(t, i)
    } else if on(t, l, K::MATCH_KW) {
        matching(t, i)
    } else if on(t, l, K::DEDUP_KW) || on(t, l, K::SELECT_KW) || on(t, l, K::UNSELECT_KW) {
        if starts(t, i) {
            list(t, i)
        } else {
            Some(i)
        }
    } else if on(t, l, K::ORDER_KW) {
        if starts(t, i) {
            order(t, i)
        } else {
            Some(i)
        }
    } else if on(t, l, K::LIMIT_KW) {
        Some(skip(t, i, K::INTEGER))
    } else {
        statements(t, i)
    }
}

/// `kind?`.
pub open spec fn skip(t: Seq<Tok>, i: int, kind: K) -> int {
    if on(t, i, kind) {
        i + 1
    } else {
        i
    }
}

/// `meta: (WORD "=" value)*`, no key a section's label.
pub open spec fn meta(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if a_word(t, i) && !label(t, i) {
        if entry(t, i) {
            meta(t, i + 3)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// `options: (IDENT "=" value)*`.
pub open spec fn options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::IDENT) {
        if entry(t, i) {
            options(t, i + 3)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// `"=" value` after the key at `i`.
pub open spec fn entry(t: Seq<Tok>, i: int) -> bool {
    on(t, i + 1, K::EQ) && value(t, i + 2)
}

/// `value: STRING | RAW_STRING | INTEGER | FLOAT | DURATION | "true" | "false" | IDENT`.
pub open spec fn value(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STRING) || on(t, i, K::RAW_STRING) || on(t, i, K::INTEGER) || on(t, i, K::FLOAT)
        || on(t, i, K::DURATION) || on(t, i, K::TRUE_KW) || on(t, i, K::FALSE_KW) || on(
        t,
        i,
        K::IDENT,
    )
}

/// `setup: (operation | statement)*`.
pub open spec fn setup(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if starts(t, i) {
        match operation(t, i) {
            Some(e) => if ahead(t, i, e) {
                setup(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `operation: ("graph_override" | "graph_exclude") "(" expr ")" | "graph_append" array
///           | statement`.
pub open spec fn operation(t: Seq<Tok>, i: int) -> Option<int> {
    if word(t, i, "graph_override"@) || word(t, i, "graph_exclude"@) {
        if on(t, i + 1, K::L_PAREN) {
            then(t, expr(t, i + 2, OR as int), K::R_PAREN)
        } else {
            None
        }
    } else if word(t, i, "graph_append"@) {
        array(t, i + 1)
    } else {
        statement(t, i)
    }
}

/// `matching: (field ("," field)* window?)?`.
pub open spec fn matching(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::VAR_TOKEN) || on(t, i, K::IDENT) && accessor(t, i + 1) {
        match fields(t, i) {
            Some(e) => if on(t, e, K::OVER_KW) || on(t, e, K::BY_KW) {
                window(t, e + 1)
            } else {
                Some(e)
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `fields: field ("," field)*`.
pub open spec fn fields(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match field(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            fields(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `window: ("over" | "by") "every"? "first"? length pivot`, after its first word.
pub open spec fn window(t: Seq<Tok>, i: int) -> Option<int> {
    let i = if word(t, i, "every"@) {
        i + 1
    } else {
        i
    };
    let i = if word(t, i, "first"@) {
        i + 1
    } else {
        i
    };
    match length(t, i) {
        Some(e) => pivot(t, e),
        None => None,
    }
}

/// `length: DURATION | INTEGER? IDENT`.
pub open spec fn length(t: Seq<Tok>, i: int) -> Option<int> {
    let unit = skip(t, i, K::INTEGER);
    if on(t, i, K::DURATION) {
        Some(i + 1)
    } else if on(t, unit, K::IDENT) {
        Some(unit + 1)
    } else {
        None
    }
}

/// `pivot: (("before" | "after") VAR)?`.
pub open spec fn pivot(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::BEFORE_KW) || on(t, i, K::AFTER_KW) {
        if on(t, i + 1, K::VAR_TOKEN) {
            Some(i + 2)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// `order: expr ("asc" | "desc")? ("," order)?`.
pub open spec fn order(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match expr(t, i, OR as int) {
        Some(e) => {
            let e = directed(t, e);
            if ahead(t, i, e) && on(t, e, K::COMMA) {
                order(t, e + 1)
            } else {
                Some(e)
            }
        },
        None => None,
    }
}

/// `("asc" | "desc")?`.
pub open spec fn directed(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::ASC_KW) || on(t, i, K::DESC_KW) {
        i + 1
    } else {
        i
    }
}

// ---- Statements
/// Whether a statement starts at token `i`, and so an expression.
pub open spec fn starts(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::VAR_TOKEN) || on(t, i, K::COUNT_TOKEN) || on(t, i, K::REF_LIST_TOKEN) || on(
        t,
        i,
        K::IDENT,
    ) || literal(t, i) || on(t, i, K::WINDOW_START_KW) || on(t, i, K::WINDOW_END_KW) || on(
        t,
        i,
        K::L_PAREN,
    ) || on(t, i, K::L_BRACK) || on(t, i, K::MINUS) || on(t, i, K::BANG) || on(t, i, K::NOT_KW)
        || on(t, i, K::ANY_KW) || on(t, i, K::ALL_KW) || on(t, i, K::IF_KW)
}

/// `statement*`: one after another, with nothing between them.
pub open spec fn statements(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if starts(t, i) {
        match statement(t, i) {
            Some(e) => if ahead(t, i, e) {
                statements(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `statement: "cross" "join" variables | ("left" | "right") "join" side "=" side | expr`.
/// `cross` starts no expression; `left` and `right` do, but before `join`.
pub open spec fn statement(t: Seq<Tok>, i: int) -> Option<int> {
    if word(t, i, "cross"@) {
        if word(t, i + 1, "join"@) {
            variables(t, i + 2)
        } else {
            None
        }
    } else if (word(t, i, "left"@) || word(t, i, "right"@)) && word(t, i + 1, "join"@) {
        match then(t, side(t, i + 2), K::EQ) {
            Some(e) => side(t, e),
            None => None,
        }
    } else {
        expr(t, i, OR as int)
    }
}

/// `variables: VAR ("," VAR)*`.
pub open spec fn variables(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !on(t, i, K::VAR_TOKEN) {
        None
    } else if on(t, i + 1, K::COMMA) {
        variables(t, i + 2)
    } else {
        Some(i + 1)
    }
}

/// `side: field | REFERENCE "." IDENT`: what an outer join compares.
pub open spec fn side(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::REF_LIST_TOKEN) {
        if on(t, i + 1, K::DOT) && on(t, i + 2, K::IDENT) {
            Some(i + 3)
        } else {
            None
        }
    } else {
        field(t, i)
    }
}

// ---- Expressions
/// The level of the binary operator at token `i`; 0 for no operator.
pub open spec fn operator(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::OR_KW) {
        OR as int
    } else if on(t, i, K::AND_KW) {
        AND as int
    } else if on(t, i, K::EQ) || on(t, i, K::NOT_EQ) || on(t, i, K::LT) || on(t, i, K::LT_EQ) || on(
        t,
        i,
        K::GT,
    ) || on(t, i, K::GT_EQ) || on(t, i, K::IN_KW) {
        COMPARISON as int
    } else if on(t, i, K::PLUS) || on(t, i, K::MINUS) {
        ADDITIVE as int
    } else if on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT) {
        MULTIPLICATIVE as int
    } else {
        0
    }
}

/// An expression whose operators are all at `level` or tighter:
///
/// - `or: and ("or" and)*`, and so `and`, `+ -` and `* / %`;
/// - `not: "not" comparison | comparison`: a `not` stands wherever an operand
///   does, and what it takes is a comparison;
/// - `comparison: additive (COMPARISON_OP additive "nocase"? | "in" members "nocase"?)*`;
/// - `sign: ("-" | "!") sign | operand`.
///
/// The levels are the parser's constants. No operator is of the level between
/// `AND` and `COMPARISON`, which is that of `not`.
pub open spec fn expr(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 20 - level,
    when OR <= level <= UNARY
{
    if level >= COMPARISON && on(t, i, K::NOT_KW) {
        expr(t, i + 1, COMPARISON as int)
    } else if level < UNARY {
        match expr(t, i, level + 1) {
            Some(e) => if ahead(t, i, e) {
                run(t, e, level)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::MINUS) || on(t, i, K::BANG) {
        expr(t, i + 1, UNARY as int)
    } else {
        operand(t, i)
    }
}

/// `(OPERATOR operand)*` after a first operand, the operators of `level`.
pub open spec fn run(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 1nat,
    when OR <= level < UNARY
{
    if operator(t, i) == level {
        match step(t, i, level) {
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

/// The operator of `level` at `i`, and what is on its right.
pub open spec fn step(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 0nat,
    when OR <= level < UNARY && operator(t, i) == level
{
    let end = if on(t, i, K::IN_KW) {
        members(t, i + 1)
    } else {
        expr(t, i + 1, level + 1)
    };
    match end {
        Some(e) => Some(
            if level == COMPARISON {
                skip(t, e, K::NOCASE_KW)
            } else {
                e
            },
        ),
        None => None,
    }
}

/// `members: ("regex" | "cidr")? REFERENCE ("." IDENT)?`, after `in`.
pub open spec fn members(t: Seq<Tok>, i: int) -> Option<int> {
    let i = if on(t, i, K::REGEX_KW) || on(t, i, K::CIDR_KW) {
        i + 1
    } else {
        i
    };
    if on(t, i, K::REF_LIST_TOKEN) {
        column(t, i + 1)
    } else {
        None
    }
}

/// `("." IDENT)?`, after a reference.
pub open spec fn column(t: Seq<Tok>, i: int) -> Option<int> {
    if !on(t, i, K::DOT) {
        Some(i)
    } else if on(t, i + 1, K::IDENT) {
        Some(i + 2)
    } else {
        None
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

/// `operand: ("any" | "all" | INTEGER) "of" array | ("any" | "all") field | primary`.
pub open spec fn operand(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    let quantifier = on(t, i, K::ANY_KW) || on(t, i, K::ALL_KW);
    if (quantifier || on(t, i, K::INTEGER)) && on(t, i + 1, K::OF_KW) {
        array(t, i + 2)
    } else if quantifier {
        field(t, i + 1)
    } else {
        primary(t, i)
    }
}

/// `literal: STRING | RAW_STRING | REGEX | INTEGER | FLOAT | DURATION | "true" | "false"`.
pub open spec fn literal(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STRING) || on(t, i, K::RAW_STRING) || on(t, i, K::REGEX_LIT) || on(t, i, K::INTEGER)
        || on(t, i, K::FLOAT) || on(t, i, K::DURATION) || on(t, i, K::TRUE_KW) || on(
        t,
        i,
        K::FALSE_KW,
    )
}

/// `primary: "(" expr ")" | VAR path | COUNT | REFERENCE (column | "." call)
///         | call "nocase"? | IDENT path | if | array | literal | window_start | window_end`.
pub open spec fn primary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, expr(t, i + 1, OR as int), K::R_PAREN)
    } else if on(t, i, K::VAR_TOKEN) {
        path(t, i + 1)
    } else if on(t, i, K::REF_LIST_TOKEN) {
        if on(t, i + 1, K::DOT) && on(t, i + 2, K::IDENT) && on(t, i + 3, K::L_PAREN) {
            arguments(t, i + 3)
        } else {
            column(t, i + 1)
        }
    } else if on(t, i, K::IDENT) {
        if on(t, i + 1, K::L_PAREN) {
            called(t, i + 1)
        } else if qualified(t, i) {
            called(t, i + 3)
        } else {
            path(t, i + 1)
        }
    } else if on(t, i, K::IF_KW) {
        conditional(t, i + 1)
    } else if on(t, i, K::L_BRACK) {
        array(t, i)
    } else if on(t, i, K::COUNT_TOKEN) || literal(t, i) || on(t, i, K::WINDOW_START_KW) || on(
        t,
        i,
        K::WINDOW_END_KW,
    ) {
        Some(i + 1)
    } else {
        None
    }
}

/// Whether a call with a namespace starts at the name `i`: `strings.to_lower(`.
pub open spec fn qualified(t: Seq<Tok>, i: int) -> bool {
    on(t, i + 1, K::ACCESS_DOT) && on(t, i + 2, K::FIELD_NAME) && on(t, i + 3, K::L_PAREN)
}

/// `arguments "nocase"?`, after a function's name.
pub open spec fn called(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    match arguments(t, i) {
        Some(e) => Some(skip(t, e, K::NOCASE_KW)),
        None => None,
    }
}

/// `conditional: "(" expr "," expr ("," expr)? ")"`, after `if`.
pub open spec fn conditional(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_PAREN) {
        match then(t, expr(t, i + 1, OR as int), K::COMMA) {
            Some(e) => if ahead(t, i, e) {
                match expr(t, e, OR as int) {
                    Some(f) => if on(t, f, K::COMMA) && ahead(t, i, f) {
                        then(t, expr(t, f + 1, OR as int), K::R_PAREN)
                    } else {
                        then(t, Some(f), K::R_PAREN)
                    },
                    None => None,
                }
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `array: "[" (expr ("," expr)* ","?)? "]"`.
pub open spec fn array(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::L_BRACK) {
        elements(t, i + 1)
    } else {
        None
    }
}

/// The rest of an array: `"]" | expr ("]" | "," elements)`.
pub open spec fn elements(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if on(t, i, K::R_BRACK) {
        Some(i + 1)
    } else {
        match expr(t, i, OR as int) {
            Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
                elements(t, e + 1)
            } else {
                then(t, Some(e), K::R_BRACK)
            },
            None => None,
        }
    }
}

/// `arguments: "(" (argument ("," argument)*)? ")"`.
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else if on(t, i + 1, K::R_PAREN) {
        Some(i + 2)
    } else {
        then(t, passed(t, i + 1), K::R_PAREN)
    }
}

/// `passed: argument ("," argument)*`.
pub open spec fn passed(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    match argument(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            passed(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `argument: IDENT path ":" ("*" | expr) | expr`.
pub open spec fn argument(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    match named(t, i) {
        Some(e) => if !ahead(t, i, e) {
            None
        } else if on(t, e, K::STAR) {
            Some(e + 1)
        } else {
            expr(t, e, OR as int)
        },
        None => expr(t, i, OR as int),
    }
}

/// `IDENT path ":"`: the name of an argument.
pub open spec fn named(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::IDENT) {
        then(t, path(t, i + 1), K::COLON)
    } else {
        None
    }
}

/// `field: VAR path | IDENT accessor path`: a bare name is no field.
pub open spec fn field(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::VAR_TOKEN) || on(t, i, K::IDENT) && accessor(t, i + 1) {
        path(t, i + 1)
    } else {
        None
    }
}

/// Whether an accessor starts at token `i`.
pub open spec fn accessor(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::ACCESS_DOT) || on(t, i, K::INDEX_L_BRACK)
}

/// `path: ("." NAME | "[" (STRING | RAW_STRING | INTEGER) "]")*`, with no
/// blank before a `.` or a `[`.
pub open spec fn path(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::ACCESS_DOT) {
        if on(t, i + 1, K::FIELD_NAME) {
            path(t, i + 2)
        } else {
            None
        }
    } else if on(t, i, K::INDEX_L_BRACK) {
        if key(t, i + 1) && on(t, i + 2, K::R_BRACK) {
            path(t, i + 3)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// Whether token `i` is an index's key.
pub open spec fn key(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STRING) || on(t, i, K::RAW_STRING) || on(t, i, K::INTEGER)
}

// ---- The levels, climbed as the parser does
/// What may follow an operand of level `ceiling + 1` in an expression of level
/// `level`: each level's operators, from the tightest.
pub open spec fn rest(t: Seq<Tok>, i: int, level: int, ceiling: int) -> Option<int>
    decreases ceiling,
{
    if ceiling < level || ceiling < OR || ceiling >= UNARY {
        Some(i)
    } else {
        match run(t, i, ceiling) {
            Some(e) => rest(t, e, level, ceiling - 1),
            None => None,
        }
    }
}

/// The tightest operators that may follow what starts at `i`: a `not` took
/// every comparison, and what is in one.
pub open spec fn ceiling(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::NOT_KW) {
        COMPARISON - 1
    } else {
        MULTIPLICATIVE as int
    }
}

/// The operators of a level go on, never back.
pub proof fn lemma_run_ahead(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level < UNARY,
        0 <= i <= t.len(),
    ensures
        run(t, i, level) matches Some(e) ==> i <= e <= t.len(),
    decreases left(t, i),
{
    if operator(t, i) == level {
        if let Some(e) = step(t, i, level) {
            if ahead(t, i, e) {
                lemma_run_ahead(t, e, level);
            }
        }
    }
}

/// No operator of a level follows a run of that level.
pub proof fn lemma_run_end(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level < UNARY,
        0 <= i <= t.len(),
    ensures
        run(t, i, level) matches Some(e) ==> operator(t, e) != level,
    decreases left(t, i),
{
    if operator(t, i) == level {
        if let Some(e) = step(t, i, level) {
            if ahead(t, i, e) {
                lemma_run_end(t, e, level);
            }
        }
    }
}

/// An expression is its tightest part and what may follow it.
pub proof fn lemma_climb(t: Seq<Tok>, i: int, level: int, top: int)
    requires
        OR <= level <= UNARY,
        level - 1 <= top < UNARY,
        on(t, i, K::NOT_KW) ==> top < COMPARISON,
        0 <= i,
        expr(t, i, top + 1) matches Some(e) ==> ahead(t, i, e),
    ensures
        expr(t, i, level) == match expr(t, i, top + 1) {
            Some(e) => rest(t, e, level, top),
            None => None,
        },
    decreases top,
{
    if top >= level {
        if let Some(e) = expr(t, i, top + 1) {
            lemma_run_ahead(t, e, top);
        }
        assert(expr(t, i, top) == match expr(t, i, top + 1) {
            Some(e) => run(t, e, top),
            None => None,
        });
        lemma_climb(t, i, level, top - 1);
    }
}

/// An expression is what starts it, before any binary operator, and what may
/// follow that.
pub proof fn lemma_tightest(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level <= UNARY,
        0 <= i,
        expr(t, i, UNARY as int) matches Some(e) ==> ahead(t, i, e),
    ensures
        expr(t, i, level) == match expr(t, i, UNARY as int) {
            Some(e) => rest(t, e, level, ceiling(t, i)),
            None => None,
        },
{
    if !on(t, i, K::NOT_KW) {
        lemma_climb(t, i, level, MULTIPLICATIVE as int);
    } else if level < COMPARISON {
        lemma_climb(t, i, level, COMPARISON - 1);
    }
}

/// No operator of the levels from `level` to `top` but one of `next`: a level
/// with none is passed over.
pub proof fn lemma_rest_skip(t: Seq<Tok>, i: int, level: int, top: int, next: int)
    requires
        OR <= level,
        next <= top < UNARY,
        operator(t, i) <= next || operator(t, i) > top,
    ensures
        rest(t, i, level, top) == rest(t, i, level, next),
    decreases top - next,
{
    if top > next && top >= level {
        lemma_rest_skip(t, i, level, top - 1, next);
    }
}

/// No expression starts at another token.
pub proof fn lemma_start(t: Seq<Tok>, i: int, level: int)
    requires
        0 <= i,
        OR <= level <= UNARY,
        !starts(t, i),
    ensures
        expr(t, i, level) is None,
    decreases UNARY - level,
{
    if level < UNARY {
        lemma_start(t, i, level + 1);
    } else {
        reveal_with_fuel(expr, 2);
        reveal_with_fuel(operand, 2);
        reveal_with_fuel(primary, 2);
        assert(primary(t, i) is None);
        assert(operand(t, i) is None);
    }
}

} // verus!
