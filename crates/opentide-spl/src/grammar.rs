//! SPL's grammar, as the specification the parser is proved equal to: each rule is a reader, from
//! where it starts to where it ends (`None` when the tokens there are not one). There is no
//! published grammar of SPL: what Splunk accepts was measured on Splunk 10.6.1's search parser
//! (`scripts/engine/oracles/README.md`).
//!
//! It is read by a proof run alone. The rules read significant tokens; SPL's keywords are words,
//! told by their text where a rule has them. A rule goes on after another only where that one read
//! a token, which the guards `ahead` say to Verus, so that the rules terminate. They refuse
//! nothing: only a rule that may be empty ends where it starts, and no guard follows one.

use crate::parser::expr::{ADDITIVE, AND, COMPARISON, MULTIPLICATIVE, NEGATION, OR};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Tok, touching};
use vstd::prelude::*;

verus! {

// ---- Tokens
/// Whether token `i` is a `kind`: past the last, none is.
pub open spec fn on(t: Seq<Tok>, i: int, kind: K) -> bool {
    0 <= i < t.len() && t[i].kind.0 == kind.code()
}

/// Whether a rule from `i` to `end` read a token.
pub open spec fn ahead(t: Seq<Tok>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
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

// ---- Words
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
pub open spec fn spells(text: Seq<char>, word: Seq<char>) -> bool {
    text.map_values(|c: char| lower(c)) == word.map_values(|c: char| lower(c))
}

/// The operators that are words are different words.
pub proof fn lemma_words(text: Seq<char>)
    ensures
        spells(text, "in"@) ==> !spells(text, "or"@) && !spells(text, "xor"@) && !spells(
            text,
            "and"@,
        ) && !spells(text, "like"@),
        spells(text, "and"@) ==> !spells(text, "xor"@),
{
    reveal(spells);
    reveal_strlit("in");
    reveal_strlit("or");
    reveal_strlit("xor");
    reveal_strlit("and");
    reveal_strlit("like");
    let low = |c: char| lower(c);
    assert("in"@.map_values(low)[0] == 'i');
    assert("or"@.map_values(low)[0] == 'o');
    assert("xor"@.map_values(low)[0] == 'x');
    assert("and"@.map_values(low)[0] == 'a');
    assert("like"@.map_values(low)[0] == 'l');
}

/// Whether token `i` is the name `text`, in any case: how Splunk reads the names of commands, of
/// `eval`'s operators and of options.
pub open spec fn word(t: Seq<Tok>, i: int, text: Seq<char>) -> bool {
    on(t, i, K::IDENT) && spells(t[i].text, text)
}

/// Whether token `i` is the name `text`, in that case alone.
pub open spec fn exactly(t: Seq<Tok>, i: int, text: Seq<char>) -> bool {
    on(t, i, K::IDENT) && t[i].text == text
}

/// Whether token `i` is `"AND" | "OR" | "NOT"`, which name nothing.
pub open spec fn reserved(t: Seq<Tok>, i: int) -> bool {
    exactly(t, i, "AND"@) || exactly(t, i, "OR"@) || exactly(t, i, "NOT"@)
}

/// Whether `text` is made of digits.
pub open spec fn digits(text: Seq<char>) -> bool {
    forall|k: int| 0 <= k < text.len() ==> '0' <= #[trigger] text[k] <= '9'
}

// ---- Expressions
/// The level of an operand with its sign, tighter than every operator's.
pub const SIGN: u8 = 7;

/// The level of the operator the word `text` is; 0 for none.
#[verifier::opaque]
pub open spec fn word_operator(text: Seq<char>) -> int {
    if spells(text, "or"@) || spells(text, "xor"@) {
        OR as int
    } else if spells(text, "and"@) {
        AND as int
    } else if spells(text, "like"@) || spells(text, "in"@) {
        COMPARISON as int
    } else {
        0
    }
}

/// The level of the binary operator at token `i`; 0 for no operator.
pub open spec fn operator(t: Seq<Tok>, i: int) -> int {
    if on(t, i, K::IDENT) {
        word_operator(t[i].text)
    } else if on(t, i, K::EQ) || on(t, i, K::EQ2) || on(t, i, K::NE) || on(t, i, K::LT) || on(
        t,
        i,
        K::GT,
    ) || on(t, i, K::LE) || on(t, i, K::GE) {
        COMPARISON as int
    } else if on(t, i, K::PLUS) || on(t, i, K::MINUS) || on(t, i, K::DOT) {
        ADDITIVE as int
    } else if on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT) {
        MULTIPLICATIVE as int
    } else {
        0
    }
}

/// Whether token `i` is a name whose parenthesis touches it.
pub open spec fn touches_parenthesis(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && on(t, i + 1, K::L_PAREN) && touching(t, i)
}

/// Whether token `i` is a negation: `"!" | "not"`, the word in any case. A parenthesis that
/// touches the word makes it the call of a function: `NOT (a=1)` negates, `NOT(a=1)` calls.
pub open spec fn negates(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::BANG) || word(t, i, "not"@) && !touches_parenthesis(t, i)
}

/// Whether token `i` is a name an operand starts with: `AND`, `OR` and `NOT` are none, but for
/// the `NOT` of a call.
pub open spec fn named(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && (!reserved(t, i) || exactly(t, i, "NOT"@) && touches_parenthesis(t, i))
}

/// Whether token `i` is `"-" | "+"`.
pub open spec fn sign(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::MINUS) || on(t, i, K::PLUS)
}

/// An expression whose operators are all at `level` or tighter:
///
/// - `or: and (("or" | "xor") and)*`, and so `and`, `+ - .` and `* / %`;
/// - `negation: NEGATION? comparison`;
/// - `comparison: additive (COMPARISON_OP additive | "in" values)?`: not associative;
/// - `signed: ("-" | "+")? primary | NEGATION comparison`.
///
/// Splunk refuses two shapes this takes, and `crate::types` reports them with the way to write them:
/// a negation that is not where a condition stands (`a = NOT b`, `NOT NOT a`), and a sign with a
/// blank after it (`- a`).
pub open spec fn expr(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 20 - level,
    when OR <= level <= SIGN
{
    if level == NEGATION {
        if negates(t, i) {
            expr(t, i + 1, COMPARISON as int)
        } else {
            expr(t, i, COMPARISON as int)
        }
    } else if level == SIGN {
        if negates(t, i) {
            expr(t, i + 1, COMPARISON as int)
        } else if sign(t, i) {
            primary(t, i + 1)
        } else {
            primary(t, i)
        }
    } else {
        match expr(t, i, level + 1) {
            Some(e) => if ahead(t, i, e) {
                tail(t, e, level)
            } else {
                None
            },
            None => None,
        }
    }
}

/// What may follow an operand of level `level + 1`, at `level` itself.
pub open spec fn tail(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 1nat,
    when OR <= level < SIGN
{
    if level == NEGATION {
        Some(i)
    } else if level == COMPARISON {
        comparison(t, i)
    } else {
        run(t, i, level)
    }
}

/// `(OPERATOR operand)*` after a first operand, the operators of `level`.
pub open spec fn run(t: Seq<Tok>, i: int, level: int) -> Option<int>
    decreases left(t, i), 0nat,
    when OR <= level < SIGN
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

/// `(COMPARISON_OP additive | "in" values)?` after the left side.
pub open spec fn comparison(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if operator(t, i) != COMPARISON {
        Some(i)
    } else {
        match if word(t, i, "in"@) {
            values(t, i + 1)
        } else {
            expr(t, i + 1, ADDITIVE as int)
        } {
            Some(e) => if ahead(t, i, e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `values: "(" list? ")" | MACRO`: a macro may stand for the list.
pub open spec fn values(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::L_PAREN) {
        arguments(t, i + 1)
    } else if on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else {
        None
    }
}

/// `list? ")"`, after the parenthesis that opens it.
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        then(t, list(t, i), K::R_PAREN)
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

/// Whether a number that starts with its point is at token `i` (`.25`): the point touches the
/// digits, and the number's token is digits alone.
pub open spec fn dotted_number(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::DOT) && on(t, i + 1, K::NUMBER_TOKEN) && touching(t, i) && digits(t[i + 1].text)
}

/// Whether token `i` is an operand by itself.
pub open spec fn single(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::MACRO_TOKEN) || on(t, i, K::NUMBER_TOKEN) || on(t, i, K::STRING_TOKEN) || on(
        t,
        i,
        K::TOKEN_NAME,
    ) || on(t, i, K::TEMPLATE_NAME)
}

/// `primary: "(" expr ")" | subsearch | MACRO | NUMBER | STRING | TOKEN_NAME | TEMPLATE_NAME
///          | name ("(" list? ")")?`.
pub open spec fn primary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, expr(t, i + 1, OR as int), K::R_PAREN)
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else if single(t, i) {
        Some(i + 1)
    } else if dotted_number(t, i) {
        Some(i + 2)
    } else if named(t, i) {
        name_or_call(t, i)
    } else {
        None
    }
}

/// `name ("(" list? ")")?`, at the name.
pub open spec fn name_or_call(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::IDENT) {
        None
    } else if on(t, i + 1, K::L_PAREN) {
        arguments(t, i + 2)
    } else {
        Some(i + 1)
    }
}

/// Whether an expression starts at token `i`, of any level: where none does, the parser reads
/// nothing and says nothing.
pub open spec fn starts(t: Seq<Tok>, i: int) -> bool {
    negates(t, i) || sign(t, i) || opens(t, i)
}

/// Whether a primary starts at token `i`.
pub open spec fn opens(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_PAREN) || on(t, i, K::L_BRACKET) || single(t, i) || dotted_number(t, i) || named(
        t,
        i,
    )
}

// ---- `where` and `eval`
/// `expr?`, what `where` takes: a token no expression starts with ends the command there.
pub open spec fn condition(t: Seq<Tok>, i: int) -> Option<int> {
    if starts(t, i) {
        expr(t, i, OR as int)
    } else {
        Some(i)
    }
}

/// `assignments: item ("," item)*`, what `eval` takes.
pub open spec fn assignments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    match item(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            assignments(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `item: assignment | expr`, the expression only where a macro leads it: the macro may stand for
/// the assignment, its name or its start.
pub open spec fn item(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::MACRO_TOKEN) {
        expr(t, i, OR as int)
    } else {
        assignment(t, i)
    }
}

/// `assignment: "-"? (IDENT | DYNAMIC_NAME | TEMPLATE_NAME | STRING) "=" expr`, the `-` touching
/// the name.
pub open spec fn assignment(t: Seq<Tok>, i: int) -> Option<int> {
    let name = if on(t, i, K::MINUS) && on(t, i + 1, K::IDENT) && on(t, i + 2, K::EQ) && touching(
        t,
        i,
    ) {
        i + 1
    } else {
        i
    };
    if assignable(t, name) && on(t, name + 1, K::EQ) {
        expr(t, name + 2, OR as int)
    } else {
        None
    }
}

/// Whether token `i` names a field `eval` can set.
pub open spec fn assignable(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) || on(t, i, K::DYNAMIC_NAME) || on(t, i, K::TEMPLATE_NAME) || on(
        t,
        i,
        K::STRING_TOKEN,
    )
}

// ---- Subsearches
/// `subsearch: "[" pipeline "]"`. Its reader is not stated yet: `parser::search::subsearch` is
/// trusted to be a function of the tokens.
pub uninterp spec fn subsearch(t: Seq<Tok>, i: int) -> Option<int>;

// ---- The levels, climbed as the parser does
/// What may follow an operand of level `ceiling + 1` in an expression of level `level`: each
/// level's operators, from the tightest.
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
        OR <= level < SIGN,
        0 <= i <= t.len(),
    ensures
        tail(t, i, level) matches Some(e) ==> i <= e <= t.len(),
    decreases left(t, i),
{
    if level != NEGATION && level != COMPARISON && operator(t, i) == level {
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
        OR <= level <= SIGN,
        level - 1 <= ceiling < SIGN,
        level <= NEGATION <= ceiling ==> !negates(t, i),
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

/// What an expression of `level` at `i` starts with, before any binary operator: a negation where
/// one may stand, or an operand.
pub open spec fn tightest(t: Seq<Tok>, i: int, level: int) -> Option<int> {
    if level <= NEGATION && negates(t, i) {
        expr(t, i, NEGATION as int)
    } else {
        expr(t, i, SIGN as int)
    }
}

/// The tightest operator that may follow [`tightest`].
pub open spec fn ceiling(t: Seq<Tok>, i: int, level: int) -> int {
    if level <= NEGATION && negates(t, i) {
        AND as int
    } else {
        MULTIPLICATIVE as int
    }
}

/// An expression is [`tightest`], and what may follow it.
pub proof fn lemma_tightest(t: Seq<Tok>, i: int, level: int)
    requires
        OR <= level <= SIGN,
        0 <= i,
        tightest(t, i, level) matches Some(e) ==> ahead(t, i, e),
    ensures
        expr(t, i, level) == match tightest(t, i, level) {
            Some(e) => rest(t, e, level, ceiling(t, i, level)),
            None => None,
        },
{
    lemma_climb(t, i, level, ceiling(t, i, level));
}

/// No operator of the levels from `level` to `ceiling`: the expression ends, and a level with none
/// is passed over.
pub proof fn lemma_rest_skip(t: Seq<Tok>, i: int, level: int, ceiling: int, next: int)
    requires
        OR <= level,
        next <= ceiling < SIGN,
        operator(t, i) <= next || operator(t, i) > ceiling,
    ensures
        rest(t, i, level, ceiling) == rest(t, i, level, next),
    decreases ceiling - next,
{
    if ceiling > next && ceiling >= level {
        lemma_rest_skip(t, i, level, ceiling - 1, next);
    }
}

} // verus!
