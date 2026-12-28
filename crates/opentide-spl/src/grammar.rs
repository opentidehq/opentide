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
use opentide_parse::{Lexeme, Tok, tokens_in, touching};
use vstd::prelude::*;

pub mod pipeline;
pub mod rest;
pub mod stats;
pub mod table;
pub mod words;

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
    if i <= t.len() {
        (t.len() - i) as nat
    } else {
        0
    }
}

/// Where a rule from `i` ended, for the rule after it, which may be empty: never before `i`.
pub open spec fn onward(i: int, end: Option<int>) -> Option<int> {
    match end {
        Some(e) => if i <= e {
            Some(e)
        } else {
            None
        },
        None => None,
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

/// Whether a number that starts with its point is at token `i` (`.25`, `.5e3`): the point touches
/// the digits. That it is a number (`.5.5` is none) `crate::operands` says.
pub open spec fn dotted_number(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::DOT) && on(t, i + 1, K::NUMBER_TOKEN) && touching(t, i)
}

/// Whether an operand that a point before it would join starts at token `i`: a parenthesis, a
/// subsearch, an operand by itself, or a name that is no operator.
pub open spec fn joined_operand(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_PAREN) || on(t, i, K::L_BRACKET) || single(t, i) || named(t, i) && operator(t, i)
        == 0
}

/// Where the number whose digits are token `i` ends. It takes a point that touches it (`1.`, as
/// in `5.*2` or `b=1.)`) but where an operand follows: there the point is the join, and
/// `crate::operands` says that Splunk reads the point into the number and refuses the search.
pub open spec fn number_end(t: Seq<Tok>, i: int) -> int {
    if on(t, i + 1, K::DOT) && touching(t, i) && !joined_operand(t, i + 2) {
        i + 2
    } else {
        i + 1
    }
}

/// Whether token `i` is an operand by itself.
pub open spec fn single(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::MACRO_TOKEN) || on(t, i, K::NUMBER_TOKEN) || on(t, i, K::STRING_TOKEN) || on(
        t,
        i,
        K::TOKEN_NAME,
    ) || on(t, i, K::TEMPLATE_NAME)
}

/// `primary: "(" expr ")" | subsearch | MACRO | NUMBER "."? | STRING | TOKEN_NAME | TEMPLATE_NAME
///          | "." NUMBER "."? | name ("(" list? ")")?`.
pub open spec fn primary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, expr(t, i + 1, OR as int), K::R_PAREN)
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else if on(t, i, K::NUMBER_TOKEN) {
        Some(number_end(t, i))
    } else if single(t, i) {
        Some(i + 1)
    } else if dotted_number(t, i) {
        Some(number_end(t, i + 1))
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
pub open spec fn condition(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 21nat,
{
    if starts(t, i) {
        expr(t, i, OR as int)
    } else {
        Some(i)
    }
}

/// `assignments: item ("," item)*`, what `eval` takes.
pub open spec fn assignments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 23nat,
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
pub open spec fn item(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 22nat,
{
    if on(t, i, K::MACRO_TOKEN) {
        expr(t, i, OR as int)
    } else {
        assignment(t, i)
    }
}

/// `assignment: "-"? (IDENT | DYNAMIC_NAME | TEMPLATE_NAME | STRING) "=" expr`, the `-` touching
/// the name.
pub open spec fn assignment(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 21nat,
{
    let name = if on(t, i, K::MINUS) && on(t, i + 1, K::IDENT) && on(t, i + 2, K::EQ) && touching(
        t,
        i,
    ) {
        i + 1
    } else {
        i
    };
    assigned(t, name)
}

/// An assignment from its name on.
pub open spec fn assigned(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    if assignable(t, i) {
        equated(t, i + 1)
    } else {
        None
    }
}

/// `"=" expr`.
pub open spec fn equated(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 19nat,
{
    if on(t, i, K::EQ) {
        expr(t, i + 1, OR as int)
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

// ---- Search terms
/// Whether a kind is a word of a search: a name, a number, a string, a wildcard or another.
pub open spec fn word_kind(kind: K) -> bool {
    kind == K::IDENT || kind == K::NUMBER_TOKEN || kind == K::STRING_TOKEN || kind == K::GLOB_TOKEN
        || kind == K::FIELD_WORD || kind == K::SEARCH_WORD_TOKEN || kind == K::CALL_WORD
}

/// Whether token `i` is `COMPARISON_OP | LOOSE_OP | "IN"`, which make the word before it a field.
pub open spec fn compared(t: Seq<Tok>, i: int) -> bool {
    compares(t, i) || loose(t, i) || exactly(t, i, "IN"@)
}

/// Whether token `i` is the `by` that ends the `where` of a `tstats`, in any case: no field.
/// `groupby` is the same word there.
pub open spec fn by(t: Seq<Tok>, i: int) -> bool {
    (word(t, i, "by"@) || word(t, i, "groupby"@)) && !compared(t, i + 1)
}

/// Whether token `i` is that `by` where a term or a value should be. Splunk looks for it between
/// blanks: `a=by` has a value.
pub open spec fn early_by(t: Seq<Tok>, i: int) -> bool {
    by(t, i) && !touching(t, i - 1)
}

/// Whether a kind is `"==" | "<>" | "=>" | "=<" | "!~"`, which Splunk parses with or without a term
/// on either side.
pub open spec fn loose_kind(kind: K) -> bool {
    kind == K::EQ2 || kind == K::LT_GT || kind == K::EQ_GT || kind == K::EQ_LT || kind
        == K::BANG_TILDE
}

/// Whether token `i` is a word of a search.
pub open spec fn search_word(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) || on(t, i, K::NUMBER_TOKEN) || on(t, i, K::STRING_TOKEN) || on(
        t,
        i,
        K::GLOB_TOKEN,
    ) || on(t, i, K::FIELD_WORD) || on(t, i, K::SEARCH_WORD_TOKEN) || on(t, i, K::CALL_WORD)
}

/// Whether token `i` compares a field with a value.
pub open spec fn compares(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::EQ) || on(t, i, K::NE) || on(t, i, K::LT) || on(t, i, K::GT) || on(t, i, K::LE)
        || on(t, i, K::GE)
}

/// Whether token `i` is a loose operator ([`loose_kind`]).
pub open spec fn loose(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::EQ2) || on(t, i, K::LT_GT) || on(t, i, K::EQ_GT) || on(t, i, K::EQ_LT) || on(
        t,
        i,
        K::BANG_TILDE,
    )
}

/// Whether token `i` is `"AND" | "OR"`. In a search only the upper case is an operator: `and` is a
/// word to look for.
pub open spec fn connects(t: Seq<Tok>, i: int) -> bool {
    exactly(t, i, "AND"@) || exactly(t, i, "OR"@)
}

/// Whether token `i` starts a term.
pub open spec fn starts_term(t: Seq<Tok>, i: int) -> bool {
    (search_word(t, i) || on(t, i, K::MACRO_TOKEN) || on(t, i, K::L_PAREN) || on(t, i, K::L_BRACKET)
        || loose(t, i)) && !reserved(t, i)
}

/// Whether terms start at token `i`: a term, or an operator.
pub open spec fn starts_search(t: Seq<Tok>, i: int) -> bool {
    starts_term(t, i) || reserved(t, i)
}

/// `search: terms?`: a token no term starts with ends it there.
///
/// With `stop`, a `by` after a term ends it (the `where` of a `tstats`). With `free`, in a group and
/// in the `where` of a command, a comma may touch what it separates.
pub open spec fn search(t: Seq<Tok>, i: int, stop: bool, free: bool) -> Option<int>
    decreases left(t, i), 10nat,
{
    if starts_search(t, i) {
        terms(t, i, stop, free)
    } else {
        Some(i)
    }
}

/// `terms: "NOT"* term ","* (("AND" | "OR")? "NOT"* term ","*)*`, where an operator is first.
pub open spec fn terms(t: Seq<Tok>, i: int, stop: bool, free: bool) -> Option<int>
    decreases left(t, i), 9nat,
{
    if connects(t, i) {
        None
    } else {
        negated(t, i, stop, free)
    }
}

/// `"NOT"* term ","*`, and the terms after them.
pub open spec fn negated(t: Seq<Tok>, i: int, stop: bool, free: bool) -> Option<int>
    decreases left(t, i), 8nat,
{
    if exactly(t, i, "NOT"@) {
        if starts_term(t, i + 1) || exactly(t, i + 1, "NOT"@) {
            negated(t, i + 1, stop, free)
        } else {
            None
        }
    } else {
        match term(t, i, stop) {
            Some(e) => if ahead(t, i, e) {
                match commas(t, e, free || !listing(t, i), apart(t, i)) {
                    Some(c) => if ahead(t, i, c) {
                        more_terms(t, c, stop, free)
                    } else {
                        None
                    },
                    None => None,
                }
            } else {
                None
            },
            None => None,
        }
    }
}

/// `(("AND" | "OR")? negated)?`, after a term and its commas.
pub open spec fn more_terms(t: Seq<Tok>, i: int, stop: bool, free: bool) -> Option<int>
    decreases left(t, i), 9nat,
{
    if !starts_search(t, i) || stop && by(t, i) {
        Some(i)
    } else if connects(t, i) {
        if starts_term(t, i + 1) || exactly(t, i + 1, "NOT"@) {
            negated(t, i + 1, stop, free)
        } else {
            None
        }
    } else {
        negated(t, i, stop, free)
    }
}

/// `","*`, which Splunk skips. After a comparison one that glues a word to the value
/// (`a=x,b`) is refused where it is not `free`. Splunk refuses `a=x,b=y`, and reads `a=x,b` as `a=x`
/// and the word `b`, which its author did not write. A value that is `apart` ends before the comma
/// whatever follows: `a="x",b=y` is two comparisons.
pub open spec fn commas(t: Seq<Tok>, i: int, free: bool, apart: bool) -> Option<int>
    decreases left(t, i),
{
    if !on(t, i, K::COMMA) {
        Some(i)
    } else if !free && glues(t, i) && !(apart && compared(t, i + 2)) {
        None
    } else {
        commas(t, i + 1, free, apart)
    }
}

/// Whether the token at `i` has nothing between it and the token before, nor and the word after.
pub open spec fn glues(t: Seq<Tok>, i: int) -> bool {
    touching(t, i - 1) && touching(t, i) && search_word(t, i + 1) && !on(t, i + 1, K::STRING_TOKEN)
        && !reserved(t, i + 1)
}

/// Whether the term at `i` compares a field.
pub open spec fn comparison_at(t: Seq<Tok>, i: int) -> bool {
    !directive(t, i) && !exactly(t, i, "IN"@) && search_word(t, i) && (compares(t, word_end(t, i))
        || loose(t, word_end(t, i)))
}

/// Whether the term at `i` compares a field with a word: a directive or a subsearch as the value ends
/// by itself, and a comma after it makes no list.
pub open spec fn listing(t: Seq<Tok>, i: int) -> bool {
    comparison_at(t, i) && !directive(t, word_end(t, i) + 1) && !on(
        t,
        word_end(t, i) + 1,
        K::L_BRACKET,
    )
}

/// Whether the value the term at `i` compares with is a string or ends in empty parentheses.
pub open spec fn apart(t: Seq<Tok>, i: int) -> bool {
    listing(t, i) && (on(t, word_end(t, i) + 1, K::STRING_TOKEN) || called(t, word_end(t, i) + 1))
}

/// `term: directive | group | subsearch | MACRO | LOOSE_OP value? | WORD after_field`. `IN` is no
/// term: it wants a field before it.
pub open spec fn term(t: Seq<Tok>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 7nat,
{
    if stop && early_by(t, i) {
        None
    } else if directive(t, i) {
        text(t, i + 2)
    } else if exactly(t, i, "IN"@) {
        None
    } else if on(t, i, K::L_PAREN) {
        group(t, i, stop)
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else if on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else if loose(t, i) {
        optional_value(t, i + 1, stop)
    } else if search_word(t, i) && i < word_end(t, i) {
        after_field(t, word_end(t, i), stop, called(t, i))
    } else {
        None
    }
}

/// `group: "(" terms ")"`.
pub open spec fn group(t: Seq<Tok>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 6nat,
{
    if on(t, i, K::L_PAREN) && starts_search(t, i + 1) {
        then(t, terms(t, i + 1, stop, true), K::R_PAREN)
    } else {
        None
    }
}

/// Whether a directive starts at token `i`: `TERM(`, `CASE(`, in upper case and with nothing before
/// the parenthesis. `TERM (a)` is a word and a group.
pub open spec fn directive(t: Seq<Tok>, i: int) -> bool {
    (exactly(t, i, "TERM"@) || exactly(t, i, "CASE"@)) && touches_parenthesis(t, i)
}

/// `(TEXT | "(" | MACRO | subsearch)* ")"?`: what is in a directive, to the first `)`. Splunk takes
/// one that is left open.
pub open spec fn text(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::TERM_TEXT_TOKEN) || on(t, i, K::L_PAREN) || on(t, i, K::MACRO_TOKEN) {
        text(t, i + 1)
    } else if on(t, i, K::L_BRACKET) {
        match subsearch(t, i) {
            Some(e) => if ahead(t, i, e) {
                text(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        Some(i)
    }
}

/// Where the word at `i` ends: empty parentheses that touch it are part of it, and so is the word that
/// touches them (`*GetCurrent()*`, `a.b()`).
pub open spec fn word_end(t: Seq<Tok>, i: int) -> int {
    glued_end(t, i + 1)
}

/// Whether the word at `i` ends in empty parentheses, `f()`: a term or a value, and no field.
pub open spec fn called(t: Seq<Tok>, i: int) -> bool {
    search_word(t, i) && (on(t, word_end(t, i) - 1, K::CALL_WORD) || on(
        t,
        word_end(t, i) - 1,
        K::R_PAREN,
    ))
}

/// Where a word ends that goes to `i` at least.
pub open spec fn glued_end(t: Seq<Tok>, i: int) -> int
    decreases left(t, i),
{
    if touching(t, i - 1) && on(t, i, K::L_PAREN) && on(t, i + 1, K::R_PAREN) && touching(t, i) {
        if touching(t, i + 1) && glued_word(t, i + 2) {
            glued_end(t, i + 3)
        } else {
            glued_end(t, i + 2)
        }
    } else {
        i
    }
}

/// Whether token `i` is a word that can go on after empty parentheses.
pub open spec fn glued_word(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::GLOB_TOKEN) || on(t, i, K::IDENT) || on(t, i, K::FIELD_WORD) || on(
        t,
        i,
        K::SEARCH_WORD_TOKEN,
    ) || on(t, i, K::NUMBER_TOKEN)
}

/// `(COMPARISON_OP value | LOOSE_OP value? | "IN" (list | MACRO))?`, after a word: with none of
/// these the word is the term. One that is `called` is a field to a loose operator alone.
pub open spec fn after_field(t: Seq<Tok>, i: int, stop: bool, called: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    if called && (compares(t, i) || exactly(t, i, "IN"@)) {
        None
    } else if compares(t, i) {
        if starts_value(t, i + 1) && !(stop && early_by(t, i + 1)) {
            value(t, i + 1)
        } else {
            None
        }
    } else if loose(t, i) {
        optional_value(t, i + 1, stop)
    } else if exactly(t, i, "IN"@) {
        if on(t, i + 1, K::L_PAREN) {
            value_list(t, i + 1, true)
        } else if on(t, i + 1, K::MACRO_TOKEN) {
            Some(i + 2)
        } else {
            None
        }
    } else {
        Some(i)
    }
}

/// Whether a value starts at token `i`: `IN` is none.
pub open spec fn starts_value(t: Seq<Tok>, i: int) -> bool {
    (search_word(t, i) || on(t, i, K::MACRO_TOKEN) || on(t, i, K::L_BRACKET)) && !reserved(t, i)
        && !exactly(t, i, "IN"@)
}

/// `value: directive | subsearch | MACRO | WORD`.
pub open spec fn value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if directive(t, i) {
        text(t, i + 2)
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else if on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else if starts_value(t, i) {
        Some(word_end(t, i))
    } else {
        None
    }
}

/// `value?`, after a loose operator.
pub open spec fn optional_value(t: Seq<Tok>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    if starts_value(t, i) && !(stop && early_by(t, i)) {
        value(t, i)
    } else {
        Some(i)
    }
}

/// `value_list: "(" ","? value (","? value)* ","? ")"`. Outside a `search` neither comma at an end is
/// read, no directive and no subsearch.
pub open spec fn value_list(t: Seq<Tok>, i: int, search: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    if !on(t, i, K::L_PAREN) {
        None
    } else if search && on(t, i + 1, K::COMMA) {
        listed(t, i + 2, search)
    } else {
        listed(t, i + 1, search)
    }
}

/// Whether a value of a list starts at token `i`. In a `search` a word that is `called` is none.
pub open spec fn starts_listed(t: Seq<Tok>, i: int, search: bool) -> bool {
    starts_value(t, i) && if search {
        directive(t, i) || !called(t, i)
    } else {
        !directive(t, i) && !on(t, i, K::L_BRACKET)
    }
}

/// One value of a list.
pub open spec fn listed_value(t: Seq<Tok>, i: int, search: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    if starts_listed(t, i, search) {
        value(t, i)
    } else {
        None
    }
}

/// `value (","? value)* ","? ")"`.
pub open spec fn listed(t: Seq<Tok>, i: int, search: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    match listed_value(t, i, search) {
        Some(e) => if ahead(t, i, e) {
            more_listed(t, e, search)
        } else {
            None
        },
        None => None,
    }
}

/// `(","? value)* ","? ")"`, after a value.
pub open spec fn more_listed(t: Seq<Tok>, i: int, search: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::COMMA) {
        if search && on(t, i + 1, K::R_PAREN) {
            Some(i + 2)
        } else {
            listed(t, i + 1, search)
        }
    } else if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        listed(t, i, search)
    }
}

/// `filter: group | WORD COMPARISON_OP value`, what `transaction` takes after `startswith=` and
/// `endswith=` beside an option's value; the word is no string.
pub open spec fn filter(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    if on(t, i, K::L_PAREN) {
        group(t, i, false)
    } else if filters(t, i) && i < word_end(t, i) {
        after_field(t, word_end(t, i), false, called(t, i))
    } else {
        None
    }
}

/// Whether token `i` is a word, and no string, that is compared.
pub open spec fn filters(t: Seq<Tok>, i: int) -> bool {
    search_word(t, i) && !on(t, i, K::STRING_TOKEN) && compares(t, i + 1)
}

// ---- Subsearches
/// `subsearch: "[" pipeline "]"`.
pub open spec fn subsearch(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::L_BRACKET) {
        then(t, pipeline::pipeline(t, i + 1, true), K::R_BRACKET)
    } else {
        None
    }
}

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
