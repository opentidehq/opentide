//! CQL's grammar, as the specification the parser is proved equal to: each
//! rule is a reader, from where it starts to where it ends (`None` when the
//! tokens there are not one). It restates CrowdStrike's published grammar
//! (`syntax-grammar-guide-subset`, docs/engine/CQL.md), which says of itself
//! that it is not enough to parse CQL, with more that CrowdStrike's own
//! content writes, or that this engine takes and a check judges later:
//!
//! - steps with no pipe between them, a pipe before the first step or after
//!   the last, a `;` after the last branch, an empty `case { }`, an empty
//!   subquery;
//! - `!` for `not`, and a negated call as a step, after `=~` and as a guard;
//! - `field <=> field` as a step;
//! - `like` with any value `=` takes, and a string or a parameter after `<`;
//! - an index in a pattern (`x=a[0]`);
//! - a parameter or an array as a saved query's argument.
//!
//! It takes no word `case` where a step may start, but before `{` or `:=`:
//! CrowdStrike's list of reserved words (the grammar's Appendix D) says to
//! quote it there.
//!
//! It is read by a proof run alone. The rules read significant tokens:
//! `tokens_in` of the source's `lexemes_of`. The lexer has already told words
//! from patterns, calls and assignment fields by where they stand; a keyword
//! is a word here, told by its text. A rule goes on after another only where
//! that one read a token, which the guards `ahead` say to Verus, so that the
//! rules terminate; every rule that a guard follows reads one, so they refuse
//! nothing.
//!
//! The rules that recurse are opaque: a proof reveals the ones it reads.
//!
//! Which operator binds tighter is the tree's to say, not this grammar's: a
//! chain of operators is one or it is not, whatever its shape.

use crate::parser::Step;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Tok, touching};
use vstd::prelude::*;

verus! {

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

/// The kinds no rule sees: white space, comments, and the end's own kind.
pub open spec fn unread() -> ISet<u16> {
    ISet::new(
        |k: u16|
            k == K::WHITESPACE.code() || k == K::LINE_COMMENT.code() || k == K::BLOCK_COMMENT.code()
                || k == K::EOF.code(),
    )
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
pub open spec fn is(text: Seq<char>, word: Seq<char>) -> bool {
    text.map_values(|c: char| lower(c)) == word.map_values(|c: char| lower(c))
}

/// Whether `:=` follows token `i`: any word there is an assignment's field.
pub open spec fn assigned(t: Seq<Tok>, i: int) -> bool {
    on(t, i + 1, K::COLON_EQ)
}

/// Whether token `i` is the keyword `text`: CQL writes `case`, `match`,
/// `like`, `true` and `false` in lower case alone.
pub open spec fn word(t: Seq<Tok>, i: int, text: Seq<char>) -> bool {
    on(t, i, K::WORD) && t[i].text == text && !assigned(t, i)
}

/// Whether token `i` is the keyword `text`, in any case: `and`, `or`, `not`.
pub open spec fn keyword(t: Seq<Tok>, i: int, text: Seq<char>) -> bool {
    on(t, i, K::WORD) && is(t[i].text, text) && !assigned(t, i)
}

/// Whether token `i` is `and`, `or` or `not`.
pub open spec fn reserved(t: Seq<Tok>, i: int) -> bool {
    keyword(t, i, "and"@) || keyword(t, i, "or"@) || keyword(t, i, "not"@)
}

/// Whether token `i` is a word that names something.
pub open spec fn plain(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::WORD) && !reserved(t, i)
}

/// Whether token `i` is `true` or `false`.
pub open spec fn boolean(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "true"@) || word(t, i, "false"@)
}

/// Whether token `i` is `"!" | "not"`.
pub open spec fn negation(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::BANG) || keyword(t, i, "not"@)
}

/// Whether token `i` is a field: a word, a tag or a string.
pub open spec fn field(t: Seq<Tok>, i: int) -> bool {
    plain(t, i) || on(t, i, K::ASSIGN_FIELD_TOKEN) || on(t, i, K::TAG_TOKEN) || on(
        t,
        i,
        K::STRING_TOKEN,
    ) || on(t, i, K::NUMBER_TOKEN) && assigned(t, i)
}

/// Whether token `i` is an unquoted pattern.
pub open spec fn pattern(t: Seq<Tok>, i: int) -> bool {
    plain(t, i) || on(t, i, K::PATTERN) || on(t, i, K::TAG_TOKEN) || on(t, i, K::NUMBER_TOKEN)
}

/// Whether token `i` is `"?" | "?{"`.
pub open spec fn question(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::QUESTION) || on(t, i, K::QUESTION_L_BRACE)
}

// ---- Pipelines and steps
/// `query: pipeline?`: whether the grammar accepts `t`.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    t.len() == 0 || pipeline(t, 0, true) == Some(t.len() as int)
}

/// `pipeline: "|"? steps ("|" steps)*`; the whole query (`top`) may end in
/// one more `|`.
#[verifier::opaque]
pub open spec fn pipeline(t: Seq<Tok>, i: int, top: bool) -> Option<int>
    decreases left(t, i), 12nat,
{
    if on(t, i, K::PIPE) {
        stages(t, i + 1, top)
    } else {
        stages(t, i, top)
    }
}

/// `steps ("|" steps)*`.
#[verifier::opaque]
pub open spec fn stages(t: Seq<Tok>, i: int, top: bool) -> Option<int>
    decreases left(t, i), 11nat,
{
    if stops(t, i, top) {
        None
    } else {
        match steps(t, i, top, None) {
            Some(e) => if !on(t, e, K::PIPE) {
                Some(e)
            } else if top && e + 1 == t.len() {
                Some(e + 1)
            } else if ahead(t, i, e) {
                stages(t, e + 1, top)
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether no step starts at token `i`: a pipe, the end, or what closes the
/// brackets a nested pipeline stands in.
pub open spec fn stops(t: Seq<Tok>, i: int, top: bool) -> bool {
    ||| !(0 <= i < t.len())
    ||| on(t, i, K::PIPE)
    ||| !top && closes(t, i)
}

/// Whether token `i` ends a nested pipeline.
pub open spec fn closes(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::R_PAREN) || on(t, i, K::R_BRACE) || on(t, i, K::R_BRACK) || on(t, i, K::SEMI)
}

/// `step*`, with nothing between two; `prev` is what the one before was.
#[verifier::opaque]
pub open spec fn steps(t: Seq<Tok>, i: int, top: bool, prev: Option<Step>) -> Option<int>
    decreases left(t, i), 10nat,
{
    if stops(t, i, top) {
        Some(i)
    } else {
        match step(t, i, prev) {
            Some(e) => if ahead(t, i, e) {
                steps(t, e, top, Some(leaves(t, i, prev)))
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// Whether the step at token `i` is an assignment: a word, a number, a tag or
/// a string, then `:=`. After a filter, one that only a pattern or a string
/// can be is more of the filter.
pub open spec fn assigns(t: Seq<Tok>, i: int, prev: Option<Step>) -> bool {
    &&& assignment_at(t, i)
    &&& prev == Some(Step::Filter) ==> !on(t, i, K::STRING_TOKEN) && names_field(t, i)
}

/// Whether `field ":="` is at token `i`.
pub open spec fn assignment_at(t: Seq<Tok>, i: int) -> bool {
    &&& on(t, i, K::WORD) || on(t, i, K::ASSIGN_FIELD_TOKEN) || on(t, i, K::NUMBER_TOKEN) || on(
        t,
        i,
        K::TAG_TOKEN,
    ) || on(t, i, K::STRING_TOKEN)
    &&& assigned(t, i)
}

/// Whether token `i` is spelled as a field alone is: with no index, and none
/// of what a pattern adds.
pub open spec fn names_field(t: Seq<Tok>, i: int) -> bool {
    assigned(t, i) && !patterned(t[i].text)
}

/// Whether `text` holds one of `[ * + - : /`.
pub open spec fn patterned(text: Seq<char>) -> bool {
    text.contains('[') || text.contains('*') || text.contains('+') || text.contains('-')
        || text.contains(':') || text.contains('/')
}

/// Whether `field "=~"` is at token `i`.
pub open spec fn shorthand_at(t: Seq<Tok>, i: int) -> bool {
    field(t, i) && !boolean(t, i) && on(t, i + 1, K::EQ_TILDE)
}

/// Whether `field "<=>"` is at token `i`.
pub open spec fn link_at(t: Seq<Tok>, i: int) -> bool {
    field(t, i) && !boolean(t, i) && on(t, i + 1, K::LT_EQ_GT)
}

/// Whether `field "match"` is at token `i`.
pub open spec fn match_at(t: Seq<Tok>, i: int) -> bool {
    field(t, i) && !boolean(t, i) && word(t, i + 1, "match"@)
}

/// Whether the step at token `i` is no filter.
pub open spec fn no_filter(t: Seq<Tok>, i: int) -> bool {
    ||| on(t, i, K::FUNCTION_NAME_TOKEN)
    ||| on(t, i, K::L_BRACK)
    ||| on(t, i, K::DOLLAR)
    ||| negation(t, i) && on(t, i + 1, K::FUNCTION_NAME_TOKEN)
    ||| word(t, i, "case"@)
    ||| shorthand_at(t, i)
    ||| link_at(t, i)
    ||| match_at(t, i)
}

/// What the step at token `i` is to the one after it.
pub open spec fn leaves(t: Seq<Tok>, i: int, prev: Option<Step>) -> Step {
    if assigns(t, i, prev) {
        Step::Assign
    } else if no_filter(t, i) {
        Step::Call
    } else {
        Step::Filter
    }
}

/// `step: assignment | call | stats | saved_query | negated_call | case |
/// field "=~" call | field "<=>" field | match | filter`. A filter follows an
/// assignment only after a pipe.
#[verifier::opaque]
pub open spec fn step(t: Seq<Tok>, i: int, prev: Option<Step>) -> Option<int>
    decreases left(t, i), 9nat,
{
    if assigns(t, i, prev) {
        expr(t, i + 2, false)
    } else if on(t, i, K::FUNCTION_NAME_TOKEN) {
        call(t, i)
    } else if on(t, i, K::L_BRACK) {
        array(t, i)
    } else if on(t, i, K::DOLLAR) {
        saved_query(t, i)
    } else if negation(t, i) && on(t, i + 1, K::FUNCTION_NAME_TOKEN) {
        call(t, i + 1)
    } else if word(t, i, "case"@) {
        case(t, i)
    } else if shorthand_at(t, i) {
        call_step(t, i + 2)
    } else if link_at(t, i) {
        if field(t, i + 2) {
            Some(i + 3)
        } else {
            None
        }
    } else if match_at(t, i) {
        match_step(t, i)
    } else if prev == Some(Step::Assign) {
        None
    } else {
        filter(t, i, true)
    }
}

// ---- Filters
/// `filter: or_filter ("and"? or_filter)*`. `steps`: a step may follow, so
/// that `case` starts one; between parentheses it is a word.
#[verifier::opaque]
pub open spec fn filter(t: Seq<Tok>, i: int, steps: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    match or_filter(t, i) {
        Some(e) => if ahead(t, i, e) {
            ands(t, e, steps)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("and"? or_filter)*`.
#[verifier::opaque]
pub open spec fn ands(t: Seq<Tok>, i: int, steps: bool) -> Option<int>
    decreases left(t, i), 6nat,
{
    if keyword(t, i, "and"@) {
        filter(t, i + 1, steps)
    } else if goes_on(t, i, steps) {
        filter(t, i, steps)
    } else {
        Some(i)
    }
}

/// Whether another filter starts at token `i`, with no `and` before it.
pub open spec fn goes_on(t: Seq<Tok>, i: int, steps: bool) -> bool {
    if on(t, i, K::WORD) {
        !names_field(t, i) && !keyword(t, i, "and"@) && !keyword(t, i, "or"@) && !(steps && word(
            t,
            i,
            "case"@,
        ))
    } else {
        on(t, i, K::TAG_TOKEN) && !names_field(t, i) || on(t, i, K::BANG) || on(
            t,
            i,
            K::STRING_TOKEN,
        ) || on(t, i, K::PATTERN) || on(t, i, K::SLASH) || question(t, i) || on(t, i, K::L_PAREN)
    }
}

/// `or_filter: unary ("or" unary)*`.
#[verifier::opaque]
pub open spec fn or_filter(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 4nat,
{
    match unary(t, i) {
        Some(e) => if ahead(t, i, e) {
            ors(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("or" unary)*`.
#[verifier::opaque]
pub open spec fn ors(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    if keyword(t, i, "or"@) {
        or_filter(t, i + 1)
    } else {
        Some(i)
    }
}

/// `unary: ("!" | "not")* primary`. A negated call is a step, and no filter.
#[verifier::opaque]
pub open spec fn unary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if !negation(t, i) {
        primary(t, i)
    } else if on(t, i + 1, K::FUNCTION_NAME_TOKEN) {
        None
    } else {
        unary(t, i + 1)
    }
}

/// `primary: "(" filter ")" | "true" | "false" | comparison | free_text`.
#[verifier::opaque]
pub open spec fn primary(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, filter(t, i + 1, false), K::R_PAREN)
    } else {
        leaf(t, i)
    }
}

/// `"true" | "false" | comparison | value`. A number alone is a word to the
/// lexer here.
pub open spec fn leaf(t: Seq<Tok>, i: int) -> Option<int> {
    if boolean(t, i) {
        Some(i + 1)
    } else if field(t, i) && compares(t, i + 1) {
        comparison(t, i)
    } else if on(t, i, K::NUMBER_TOKEN) {
        None
    } else {
        value(t, i)
    }
}

/// Whether token `i` is an operator between a field and a value.
pub open spec fn compares(t: Seq<Tok>, i: int) -> bool {
    matches_op(t, i) || on(t, i, K::LT) || on(t, i, K::LT_EQ) || on(t, i, K::GT) || on(
        t,
        i,
        K::GT_EQ,
    )
}

/// Whether token `i` is `"=" | "!=" | "like"`.
pub open spec fn matches_op(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::EQ) || on(t, i, K::NOT_EQ) || word(t, i, "like"@)
}

/// `comparison: field ("=" | "!=" | "like") value | field ("<" | "<=" | ">" |
/// ">=") (NUMBER | STRING | parameter)`.
pub open spec fn comparison(t: Seq<Tok>, i: int) -> Option<int> {
    if matches_op(t, i + 1) {
        value(t, i + 2)
    } else {
        bound(t, i + 2)
    }
}

/// `value: STRING | regex | parameter | pattern`.
pub open spec fn value(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::SLASH) {
        regex(t, i)
    } else if question(t, i) {
        parameter(t, i)
    } else if on(t, i, K::STRING_TOKEN) || pattern(t, i) {
        Some(i + 1)
    } else {
        None
    }
}

/// `NUMBER | STRING | parameter`.
pub open spec fn bound(t: Seq<Tok>, i: int) -> Option<int> {
    if question(t, i) {
        parameter(t, i)
    } else if on(t, i, K::NUMBER_TOKEN) || on(t, i, K::STRING_TOKEN) {
        Some(i + 1)
    } else {
        None
    }
}

/// `regex: "/" REGEX_PATTERN "/" REGEX_FLAGS?`.
pub open spec fn regex(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i + 1, K::REGEX_PATTERN_TOKEN) && on(t, i + 2, K::SLASH) {
        if on(t, i + 3, K::REGEX_FLAGS_TOKEN) {
            Some(i + 4)
        } else {
            Some(i + 3)
        }
    } else {
        None
    }
}

/// `parameter: "?" name | "?{" name "=" (STRING | pattern) "}"`: the name
/// touches the `?`.
pub open spec fn parameter(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::QUESTION_L_BRACE) {
        if parameter_name(t, i + 1, true) && on(t, i + 2, K::EQ) && (on(t, i + 3, K::STRING_TOKEN)
            || pattern(t, i + 3)) && on(t, i + 4, K::R_BRACE) {
            Some(i + 5)
        } else {
            None
        }
    } else if touching(t, i) && parameter_name(t, i + 1, false) {
        Some(i + 2)
    } else {
        None
    }
}

/// Whether token `i` is a parameter's name.
pub open spec fn parameter_name(t: Seq<Tok>, i: int, braced: bool) -> bool {
    on(t, i, K::STRING_TOKEN) || on(t, i, K::PARAMETER_NAME_TOKEN) || braced && (plain(t, i) || on(
        t,
        i,
        K::PATTERN,
    ) || on(t, i, K::TAG_TOKEN))
}

// ---- Steps other than filters
/// `call_step: ("!" | "not")? call`.
#[verifier::opaque]
pub open spec fn call_step(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on(t, i, K::FUNCTION_NAME_TOKEN) {
        call(t, i)
    } else if negation(t, i) && on(t, i + 1, K::FUNCTION_NAME_TOKEN) {
        call(t, i + 1)
    } else {
        None
    }
}

/// `case: "case" "{" (branches ";"?)? "}"`.
#[verifier::opaque]
pub open spec fn case(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !on(t, i + 1, K::L_BRACE) || !(0 <= i) {
        None
    } else if on(t, i + 2, K::R_BRACE) {
        Some(i + 3)
    } else {
        then(t, branches(t, i + 2), K::R_BRACE)
    }
}

/// `pipeline (";" pipeline)* ";"?`, before the `}`.
#[verifier::opaque]
pub open spec fn branches(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    match pipeline(t, i, false) {
        Some(e) => if on(t, e, K::SEMI) && ahead(t, i, e) {
            if on(t, e + 1, K::R_BRACE) {
                Some(e + 1)
            } else {
                branches(t, e + 1)
            }
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `match: field "match" "{" arms ";"? "}"`.
#[verifier::opaque]
pub open spec fn match_step(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i + 2, K::L_BRACE) && 0 <= i {
        then(t, arms(t, i + 3), K::R_BRACE)
    } else {
        None
    }
}

/// `arm (";" arm)* ";"?`, before the `}`.
#[verifier::opaque]
pub open spec fn arms(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 14nat,
{
    match arm(t, i) {
        Some(e) => if on(t, e, K::SEMI) && ahead(t, i, e) {
            if on(t, e + 1, K::R_BRACE) {
                Some(e + 1)
            } else {
                arms(t, e + 1)
            }
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `arm: guard "=>" pipeline`.
#[verifier::opaque]
pub open spec fn arm(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 13nat,
{
    match then(t, guard(t, i), K::FAT_ARROW) {
        Some(e) => if ahead(t, i, e) {
            pipeline(t, e, false)
        } else {
            None
        },
        None => None,
    }
}

/// `guard: STRING | regex | parameter | call_step | "true" | "false" | pattern`.
#[verifier::opaque]
pub open spec fn guard(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if on(t, i, K::FUNCTION_NAME_TOKEN) || negation(t, i) {
        call_step(t, i)
    } else {
        value(t, i)
    }
}

/// `saved_query: "$" (NAME | STRING) "(" (named_value ("," named_value)*)? ")"`:
/// the `(` touches the name.
#[verifier::opaque]
pub open spec fn saved_query(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !(on(t, i + 1, K::SAVED_QUERY_NAME_TOKEN) || on(t, i + 1, K::STRING_TOKEN)) || !touching(
        t,
        i + 1,
    ) || !on(t, i + 2, K::L_PAREN) || !(0 <= i) {
        None
    } else if on(t, i + 3, K::R_PAREN) {
        Some(i + 4)
    } else {
        then(t, named_values(t, i + 3), K::R_PAREN)
    }
}

/// `named_value ("," named_value)*`.
#[verifier::opaque]
pub open spec fn named_values(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    match named_value(t, i) {
        Some(e) => if on(t, e, K::COMMA) && ahead(t, i, e) {
            named_values(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `named_value: (STRING | pattern) "=" (STRING | pattern | parameter | array)`.
#[verifier::opaque]
pub open spec fn named_value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if !(on(t, i, K::STRING_TOKEN) || pattern(t, i)) || !on(t, i + 1, K::EQ) {
        None
    } else if on(t, i + 2, K::L_BRACK) {
        array(t, i + 2)
    } else if on(t, i + 2, K::SLASH) {
        None
    } else {
        value(t, i + 2)
    }
}

// ---- Function calls and expressions
/// `call: FUNCTION_NAME "(" (argument ("," argument)*)? ")"`.
#[verifier::opaque]
pub open spec fn call(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !on(t, i + 1, K::L_PAREN) || !(0 <= i) {
        None
    } else if on(t, i + 2, K::R_PAREN) {
        Some(i + 3)
    } else {
        then(t, arguments(t, i + 2), K::R_PAREN)
    }
}

/// `argument ("," argument)*`.
#[verifier::opaque]
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 9nat,
{
    match argument(t, i) {
        Some(e) => if on(t, e, K::COMMA) && ahead(t, i, e) {
            arguments(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `argument: (name "=")? expression`.
#[verifier::opaque]
pub open spec fn argument(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    if named(t, i) {
        expr(t, i + 2, true)
    } else {
        expr(t, i, true)
    }
}

/// Whether `text` holds a `+` or a `-`.
pub open spec fn signed(text: Seq<char>) -> bool {
    text.contains('+') || text.contains('-')
}

/// Whether `name "="` is at token `i`: a field's name, which may start with a
/// digit, and no `true` or `false`.
pub open spec fn named(t: Seq<Tok>, i: int) -> bool {
    &&& on(t, i + 1, K::EQ)
    &&& plain(t, i) && !boolean(t, i) || on(t, i, K::STRING_TOKEN) || on(t, i, K::TAG_TOKEN) || on(
        t,
        i,
        K::NUMBER_TOKEN,
    ) && !signed(t[i].text)
}

/// `expression: operand (operator operand)* (IDENTIFIER ":" expression)*`, the
/// last only with `attributes`, and none in one.
#[verifier::opaque]
pub open spec fn expr(t: Seq<Tok>, i: int, attributes: bool) -> Option<int>
    decreases left(t, i), 6nat,
{
    match operand(t, i) {
        Some(e) => if ahead(t, i, e) {
            match operations(t, e) {
                Some(f) => if attributes && ahead(t, i, f) {
                    attribute_list(t, f)
                } else {
                    Some(f)
                },
                None => None,
            }
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `(operator operand)*`.
#[verifier::opaque]
pub open spec fn operations(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 6nat,
{
    if operator(t, i) {
        match operand(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                operations(t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// Whether token `i` is an operator between two operands.
pub open spec fn operator(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT) || on(t, i, K::PLUS) || on(
        t,
        i,
        K::MINUS,
    ) || on(t, i, K::EQ_EQ) || on(t, i, K::NOT_EQ) || on(t, i, K::LT) || on(t, i, K::LT_EQ) || on(
        t,
        i,
        K::GT,
    ) || on(t, i, K::GT_EQ) || on(t, i, K::LT_EQ_GT)
}

/// Whether an attribute (`name ":"`) is at token `i`.
pub open spec fn attribute_at(t: Seq<Tok>, i: int) -> bool {
    plain(t, i) && on(t, i + 1, K::COLON)
}

/// `(IDENTIFIER ":" expression)*`.
#[verifier::opaque]
pub open spec fn attribute_list(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    if attribute_at(t, i) {
        match expr(t, i + 2, false) {
            Some(e) => if ahead(t, i, e) {
                attribute_list(t, e)
            } else {
                Some(e)
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// Whether token `i` is `"-" | "!"`.
pub open spec fn sign(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::MINUS) || on(t, i, K::BANG)
}

/// Whether a named subquery (`name ":" "{"`) is at token `i`.
pub open spec fn named_subquery_at(t: Seq<Tok>, i: int) -> bool {
    plain(t, i) && !boolean(t, i) && on(t, i + 1, K::COLON) && on(t, i + 2, K::L_BRACE)
}

/// `operand: ("-" | "!")? ("(" expression ")" | subquery | call | array |
/// name ":" subquery | parameter | NUMBER | STRING | TAG | pattern)`: one sign.
#[verifier::opaque]
pub open spec fn operand(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, expr(t, i + 1, true), K::R_PAREN)
    } else if on(t, i, K::L_BRACE) {
        subquery(t, i)
    } else if on(t, i, K::FUNCTION_NAME_TOKEN) {
        call(t, i)
    } else if on(t, i, K::L_BRACK) {
        array(t, i)
    } else if sign(t, i) {
        if sign(t, i + 1) {
            None
        } else {
            operand(t, i + 1)
        }
    } else if named_subquery_at(t, i) {
        subquery(t, i + 2)
    } else if question(t, i) {
        parameter(t, i)
    } else if on(t, i, K::STRING_TOKEN) || pattern(t, i) {
        Some(i + 1)
    } else {
        None
    }
}

/// `subquery: "{" pipeline? "}"`.
#[verifier::opaque]
pub open spec fn subquery(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !(0 <= i < t.len()) {
        None
    } else if on(t, i + 1, K::R_BRACE) {
        Some(i + 2)
    } else {
        then(t, pipeline(t, i + 1, false), K::R_BRACE)
    }
}

/// `array: "[" (element ("," element)*)? "]"`.
#[verifier::opaque]
pub open spec fn array(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !(0 <= i < t.len()) {
        None
    } else if on(t, i + 1, K::R_BRACK) {
        Some(i + 2)
    } else {
        then(t, elements(t, i + 1), K::R_BRACK)
    }
}

/// `element ("," element)*`.
#[verifier::opaque]
pub open spec fn elements(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 9nat,
{
    match element(t, i) {
        Some(e) => if on(t, e, K::COMMA) && ahead(t, i, e) {
            elements(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// The value of an array element that assigns: `call`.
#[verifier::opaque]
pub open spec fn assigned_call(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    if on(t, i, K::FUNCTION_NAME_TOKEN) {
        call(t, i)
    } else {
        None
    }
}

/// `element: field ":=" call | expression`.
#[verifier::opaque]
pub open spec fn element(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    if assignment_at(t, i) {
        assigned_call(t, i + 2)
    } else {
        expr(t, i, true)
    }
}

} // verus!
