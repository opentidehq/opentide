//! The grammar of exabeam-1.0, as the specification the parser is proved equal
//! to: each rule is a reader, from where it starts to where it ends (`None`
//! when the text there is not one). It restates the EBNF of
//! opentidehq/specifications' `specs/languages/exabeam-1.0.md`, with the order
//! in which its rules are tried written out.
//!
//! It is read by a proof run alone. The rules read characters, for the
//! language has no tokens that hold everywhere (`10-5` is a word, a bound or
//! free text). Every rule but the ones under "Words" starts at a character
//! that is no blank and ends past the blanks after its last one ([`after`]).
//! A rule goes on after another only where that one read a character, which
//! the guards `ahead` say to Verus, so that the rules terminate. They refuse
//! nothing: only a rule that may be empty ends where it starts, and no guard
//! follows one.
//!
//! What the checks report on a query that parses (`crate::check`: a call's
//! arguments, the order of the clauses, a range's bounds) is not here.

use crate::parser::Last;
use crate::scan::Class;
use vstd::prelude::*;
use vstd::std_specs::char::is_white_space;

verus! {

// ---- Characters
/// Whether `c`, past ASCII, is a letter or a digit (`char::is_alphanumeric`).
pub uninterp spec fn wide_alphanumeric(c: char) -> bool;

pub open spec fn letter(c: char) -> bool {
    'a' <= c <= 'z' || 'A' <= c <= 'Z'
}

pub open spec fn digit(c: char) -> bool {
    '0' <= c <= '9'
}

/// What makes a word longer: a letter, a digit, `_`, `.` or `-`.
pub open spec fn runs_on(c: char) -> bool {
    if c < '\u{80}' {
        letter(c) || digit(c) || c == '_' || c == '.' || c == '-'
    } else {
        wide_alphanumeric(c)
    }
}

/// `c` in lower case, when it is an ASCII letter.
pub open spec fn lower(c: char) -> int {
    if 'A' <= c <= 'Z' {
        c as int + 32
    } else {
        c as int
    }
}

pub open spec fn within(class: Class, c: char) -> bool {
    match class {
        Class::Blank => is_white_space(c),
        Class::Bare => !is_white_space(c) && !(c == '(' || c == ')' || c == '[' || c == ']' || c
            == '{' || c == '}' || c == ',' || c == '"' || c == '\'' || c == '|' || c == '=' || c
            == '<' || c == '>' || c == '!'),
        Class::Bound => !is_white_space(c) && c != ']' && c != '}',
        Class::Field => letter(c) || digit(c) || c == '_' || c == '-',
        Class::Name => letter(c) || digit(c) || c == '_',
        Class::Digit => digit(c),
        Class::Address => digit(c) || 'a' <= c <= 'f' || 'A' <= c <= 'F' || c == ':' || c == '.',
        Class::Skipped => c != ')',
    }
}

/// Whether the character at `i` is `c`: past the last, none is.
pub open spec fn on(t: Seq<char>, i: int, c: char) -> bool {
    0 <= i < t.len() && t[i] == c
}

pub open spec fn quote(t: Seq<char>, i: int) -> bool {
    on(t, i, '"') || on(t, i, '\'')
}

/// How many characters are left at `i`.
pub open spec fn left(t: Seq<char>, i: int) -> nat {
    if 0 <= i <= t.len() {
        (t.len() - i) as nat
    } else {
        0
    }
}

/// Whether a rule from `i` to `end` read a character.
pub open spec fn ahead(t: Seq<char>, i: int, end: int) -> bool {
    0 <= i < end <= t.len()
}

// ---- Words: from a character to the one after the last
/// The end of the run of `class` at `i`.
pub open spec fn run(t: Seq<char>, i: int, class: Class) -> int
    decreases left(t, i),
{
    if 0 <= i < t.len() && within(class, t[i]) {
        run(t, i + 1, class)
    } else {
        i
    }
}

/// Past the blanks at `i`.
pub open spec fn after(t: Seq<char>, i: int) -> int {
    run(t, i, Class::Blank)
}

/// The end of the string at `i`.
pub open spec fn string_end(t: Seq<char>, i: int) -> Option<int> {
    if quote(t, i) {
        closing(t, i + 1, t[i])
    } else {
        None
    }
}

/// The end of a string whose body goes on at `i`, up to its `quote`. A
/// backslash takes the next character, and no string holds a NUL.
pub open spec fn closing(t: Seq<char>, i: int, quote: char) -> Option<int>
    decreases left(t, i),
{
    if !(0 <= i < t.len()) || t[i] == '\0' {
        None
    } else if t[i] == quote {
        Some(i + 1)
    } else if t[i] == '\\' {
        if on(t, i + 1, '\0') {
            None
        } else {
            closing(t, i + 2, quote)
        }
    } else {
        closing(t, i + 1, quote)
    }
}

pub open spec fn name_start(t: Seq<char>, i: int) -> bool {
    0 <= i < t.len() && (letter(t[i]) || t[i] == '_')
}

/// The end of the field's name at `i`: `field_part , { "." , field_part }`.
pub open spec fn field_end(t: Seq<char>, i: int) -> Option<int>
    decreases left(t, i),
{
    if name_start(t, i) {
        let e = run(t, i + 1, Class::Field);
        if on(t, e, '.') && ahead(t, i, e) {
            match field_end(t, e + 1) {
                Some(more) => Some(more),
                None => Some(e),
            }
        } else {
            Some(e)
        }
    } else {
        None
    }
}

/// The end of the non-empty run of `class` at `i`.
pub open spec fn some_run(t: Seq<char>, i: int, class: Class) -> Option<int> {
    if run(t, i, class) > i {
        Some(run(t, i, class))
    } else {
        None
    }
}

/// Whether the text from `i` starts with `word` (in lower case), in any case.
pub open spec fn starts(t: Seq<char>, i: int, word: Seq<char>) -> bool {
    &&& 0 <= i <= i + word.len() <= t.len()
    &&& forall|k: int| 0 <= k < word.len() ==> lower(#[trigger] t[i + k]) == word[k] as int
}

/// Whether `word` is at `i`, whole.
pub open spec fn word_at(t: Seq<char>, i: int, word: Seq<char>) -> bool {
    starts(t, i, word) && !(i + word.len() < t.len() && runs_on(t[i + word.len()]))
}

/// Whether the text from `i` to `end` is `word`, in any case.
pub open spec fn is(t: Seq<char>, i: int, end: int, word: Seq<char>) -> bool {
    end == i + word.len() && starts(t, i, word)
}

/// Whether the text from `i` to `end` is `AND`, `OR` or `NOT`.
pub open spec fn boolean(t: Seq<char>, i: int, end: int) -> bool {
    is(t, i, end, "and"@) || is(t, i, end, "or"@) || is(t, i, end, "not"@)
}

/// Whether the text from `i` to `end` is a filter operator.
pub open spec fn operator_word(t: Seq<char>, i: int, end: int) -> bool {
    boolean(t, i, end) || is(t, i, end, "to"@) || is(t, i, end, "in"@)
}

/// Whether the text from `i` to `end` starts a clause.
pub open spec fn clause_word(t: Seq<char>, i: int, end: int) -> bool {
    is(t, i, end, "select"@) || is(t, i, end, "from"@) || is(t, i, end, "where"@) || is(
        t,
        i,
        end,
        "as"@,
    ) || is(t, i, end, "group-by"@) || is(t, i, end, "order-by"@) || is(t, i, end, "limit"@) || is(
        t,
        i,
        end,
        "foreach"@,
    )
}

/// Whether a clause keyword is at `i`, whole.
pub open spec fn clause_at(t: Seq<char>, i: int) -> bool {
    word_at(t, i, "select"@) || word_at(t, i, "from"@) || word_at(t, i, "where"@) || word_at(
        t,
        i,
        "as"@,
    ) || hyphen_word(t, i) || word_at(t, i, "limit"@) || word_at(t, i, "foreach"@)
}

pub open spec fn hyphen_word(t: Seq<char>, i: int) -> bool {
    word_at(t, i, "group-by"@) || word_at(t, i, "order-by"@)
}

/// Whether the text from `i` to `end` holds a `-`.
pub open spec fn hyphen(t: Seq<char>, i: int, end: int) -> bool {
    exists|k: int| i <= k < end && on(t, k, '-')
}

/// `number`: `[ "+" | "-" ] , digit , { digit } , [ "." , digit , { digit } ]`,
/// from `i` to `end`.
pub open spec fn number(t: Seq<char>, i: int, end: int) -> bool {
    let from = if on(t, i, '+') || on(t, i, '-') {
        i + 1
    } else {
        i
    };
    let whole = run(t, from, Class::Digit);
    whole > from && (whole == end || on(t, whole, '.') && run(t, whole + 1, Class::Digit) > whole
        + 1 && run(t, whole + 1, Class::Digit) == end)
}

// ---- Tokens: from a character to the next that is no blank
/// The character `c` at `i`.
pub open spec fn lit(t: Seq<char>, i: int, c: char) -> Option<int> {
    if on(t, i, c) {
        Some(after(t, i + 1))
    } else {
        None
    }
}

/// The keyword `word` at `i`.
pub open spec fn keyword(t: Seq<char>, i: int, word: Seq<char>) -> Option<int> {
    if word_at(t, i, word) {
        Some(after(t, i + word.len()))
    } else {
        None
    }
}

/// `end` of a word, then the blanks after it.
pub open spec fn past(t: Seq<char>, end: Option<int>) -> Option<int> {
    match end {
        Some(e) => Some(after(t, e)),
        None => None,
    }
}

/// A rule that ended at `end`, then the character `c`.
pub open spec fn then(t: Seq<char>, end: Option<int>, c: char) -> Option<int> {
    match end {
        Some(e) => lit(t, e, c),
        None => None,
    }
}

pub open spec fn string(t: Seq<char>, i: int) -> Option<int> {
    past(t, string_end(t, i))
}

/// The end of a field's name where a statement or a call takes one: never
/// `AND`, `OR` or `NOT`, nor `GROUP-BY` or `ORDER-BY`.
pub open spec fn column_end(t: Seq<char>, i: int) -> Option<int> {
    match field_end(t, i) {
        Some(e) => if hyphen_word(t, i) || boolean(t, i, e) {
            None
        } else {
            Some(e)
        },
        None => None,
    }
}

pub open spec fn column_name(t: Seq<char>, i: int) -> Option<int> {
    past(t, column_end(t, i))
}

/// `name`, whole: after `AS` or `FROM`.
#[verifier::opaque]
pub open spec fn alias(t: Seq<char>, i: int) -> Option<int> {
    if name_start(t, i) {
        let e = run(t, i + 1, Class::Name);
        if e < t.len() && runs_on(t[e]) {
            None
        } else {
            Some(after(t, e))
        }
    } else {
        None
    }
}

/// `positive_integer`.
#[verifier::opaque]
pub open spec fn positive(t: Seq<char>, i: int) -> Option<int> {
    let e = run(t, i, Class::Digit);
    if exists|k: int| i <= k < e && #[trigger] t[k] != '0' {
        Some(after(t, e))
    } else {
        None
    }
}

// ---- The filter
/// Whether a filter ends at `i`: at the text's end, a closing bracket or a
/// pipe, and in a statement (`stop`) at a clause.
pub open spec fn at_stop(t: Seq<char>, i: int, stop: bool) -> bool {
    i >= t.len() || on(t, i, ')') || on(t, i, ']') || on(t, i, '|') || stop && clause_at(t, i)
}

/// `or_expr = and_expr , { "OR" , and_expr }`.
pub open spec fn or_expr(t: Seq<char>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 6nat,
{
    match and_expr(t, i, stop) {
        Some(e) => if ahead(t, i, e) {
            ors(t, e, stop)
        } else {
            None
        },
        None => None,
    }
}

/// `{ "OR" , and_expr }`.
pub open spec fn ors(t: Seq<char>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 7nat,
{
    match keyword(t, i, "or"@) {
        Some(e) => if ahead(t, i, e) {
            or_expr(t, e, stop)
        } else {
            None
        },
        None => Some(i),
    }
}

/// `and_expr = unary , { [ "AND" ] , unary }`.
pub open spec fn and_expr(t: Seq<char>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    match unary(t, i, stop) {
        Some(e) => if ahead(t, i, e) {
            ands(t, e, stop)
        } else {
            None
        },
        None => None,
    }
}

/// `{ [ "AND" ] , unary }`.
pub open spec fn ands(t: Seq<char>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 5nat,
{
    match keyword(t, i, "and"@) {
        Some(e) => if ahead(t, i, e) {
            and_expr(t, e, stop)
        } else {
            None
        },
        None => if at_stop(t, i, stop) || word_at(t, i, "or"@) {
            Some(i)
        } else {
            and_expr(t, i, stop)
        },
    }
}

/// `unary = "NOT" , unary | primary`.
pub open spec fn unary(t: Seq<char>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    match keyword(t, i, "not"@) {
        Some(e) => if ahead(t, i, e) {
            unary(t, e, stop)
        } else {
            None
        },
        None => primary(t, i, stop),
    }
}

/// `primary = "(" , or_expr , ")" | term`: no clause starts in parentheses.
pub open spec fn primary(t: Seq<char>, i: int, stop: bool) -> Option<int>
    decreases left(t, i), 2nat,
{
    match lit(t, i, '(') {
        Some(e) => if ahead(t, i, e) {
            then(t, or_expr(t, e, false), ')')
        } else {
            None
        },
        None => term(t, i, stop),
    }
}

/// `term = field_term | context_term | call | free_text`: what follows a
/// field's name decides.
#[verifier::opaque]
pub open spec fn term(t: Seq<char>, i: int, stop: bool) -> Option<int> {
    if i >= t.len() {
        None
    } else if quote(t, i) {
        string(t, i)
    } else if on(t, i, '*') && run(t, i + 1, Class::Bare) == i + 1 {
        // A lone `*`, which the checks report.
        Some(after(t, i + 1))
    } else if word_at(t, i, "and"@) || word_at(t, i, "or"@) || word_at(t, i, "not"@) {
        None
    } else {
        match field_end(t, i) {
            Some(e) => {
                let next = after(t, e);
                if on(t, next, '(') && !hyphen(t, i, e) {
                    call(t, next)
                } else if operator_at(t, next) {
                    field_term(t, next, stop)
                } else if word_at(t, next, "in"@) {
                    context_term(t, next)
                } else {
                    free_text(t, i, stop)
                }
            },
            None => free_text(t, i, stop),
        }
    }
}

/// `free_text`, a bare word: no operator, and no clause's keyword in a
/// statement.
#[verifier::opaque]
pub open spec fn free_text(t: Seq<char>, i: int, stop: bool) -> Option<int> {
    match some_run(t, i, Class::Bare) {
        Some(e) => if operator_word(t, i, e) || stop && clause_word(t, i, e) {
            None
        } else {
            Some(after(t, e))
        },
        None => None,
    }
}

/// Whether a match or comparison operator starts at `i`; `!=` too, which the
/// checks report.
pub open spec fn operator_at(t: Seq<char>, i: int) -> bool {
    on(t, i, ':') || on(t, i, '=') || on(t, i, '<') || on(t, i, '>') || on(t, i, '!') && on(
        t,
        i + 1,
        '=',
    )
}

/// The end of the `compare_op` at `i`.
pub open spec fn compare_op(t: Seq<char>, i: int) -> Option<int> {
    if on(t, i, '<') || on(t, i, '>') {
        Some(
            if on(t, i + 1, '=') {
                i + 2
            } else {
                i + 1
            },
        )
    } else {
        None
    }
}

/// `match_op , value | [ ":" | "=" ] , compare_op , comparand`, a field term
/// after its field.
#[verifier::opaque]
pub open spec fn field_term(t: Seq<char>, i: int, stop: bool) -> Option<int> {
    if (on(t, i, '=') || on(t, i, '!')) && on(t, i + 1, '=') {
        value(t, after(t, i + 2), stop)
    } else {
        let next = if on(t, i, ':') || on(t, i, '=') {
            after(t, i + 1)
        } else {
            i
        };
        match compare_op(t, next) {
            Some(e) => scalar(t, after(t, e), true),
            None => value(t, next, stop),
        }
    }
}

/// `value = string | scalar | list | range | cidr | call`.
#[verifier::opaque]
pub open spec fn value(t: Seq<char>, i: int, stop: bool) -> Option<int> {
    if on(t, i, '(') {
        items(t, after(t, i + 1))
    } else if on(t, i, '[') || on(t, i, '{') {
        range(t, i)
    } else {
        match column_end(t, i) {
            Some(e) => if on(t, after(t, e), '(') && !hyphen(t, i, e) {
                call(t, after(t, e))
            } else {
                plain_value(t, i, stop)
            },
            None => plain_value(t, i, stop),
        }
    }
}

/// `string | scalar`: no clause's keyword in a statement.
pub open spec fn plain_value(t: Seq<char>, i: int, stop: bool) -> Option<int> {
    if stop && clause_word(t, i, run(t, i, Class::Bare)) {
        None
    } else {
        scalar(t, i, false)
    }
}

/// `string | scalar`, or, `compared`, `comparand`. That a compared string
/// holds a number is the checks'.
#[verifier::opaque]
pub open spec fn scalar(t: Seq<char>, i: int, compared: bool) -> Option<int> {
    if quote(t, i) {
        string(t, i)
    } else {
        match some_run(t, i, Class::Bare) {
            Some(e) => if operator_word(t, i, e) || !(if on(t, i, '@') {
                field_end(t, i + 1) == Some(e) && !boolean(t, i + 1, e)
            } else {
                compared ==> number(t, i, e)
            }) {
                None
            } else {
                Some(after(t, e))
            },
            None => None,
        }
    }
}

/// `list_item , { "," , list_item } , ")"`.
pub open spec fn items(t: Seq<char>, i: int) -> Option<int>
    decreases left(t, i),
{
    match scalar(t, i, false) {
        Some(e) => match lit(t, e, ',') {
            Some(next) => if ahead(t, i, next) {
                items(t, next)
            } else {
                None
            },
            None => lit(t, e, ')'),
        },
        None => None,
    }
}

/// `range` or `cidr`, at its opening bracket. That the brackets match, and
/// what the bounds are, is the checks'.
#[verifier::opaque]
pub open spec fn range(t: Seq<char>, i: int) -> Option<int> {
    match cidr(t, i + 1) {
        Some(e) if on(t, i, '[') => lit(t, after(t, e.1), ']'),
        _ => match bound(t, after(t, i + 1)) {
            Some(e) => if range_to(t, e) {
                match bound(t, after(t, e + 2)) {
                    Some(end) => if on(t, end, ']') || on(t, end, '}') {
                        Some(after(t, end + 1))
                    } else {
                        None
                    },
                    None => None,
                }
            } else {
                None
            },
            None => None,
        },
    }
}

/// Whether `TO` is at `i`: a `-` after it opens a negative number.
pub open spec fn range_to(t: Seq<char>, i: int) -> bool {
    starts(t, i, "to"@) && (word_at(t, i, "to"@) || on(t, i + 2, '-'))
}

/// `address , "/" , digits` before a `]`, blanks around it: where it starts
/// and ends. Three digits at most.
pub open spec fn cidr(t: Seq<char>, i: int) -> Option<(int, int)> {
    let from = after(t, i);
    let slash = run(t, from, Class::Address);
    let end = run(t, slash + 1, Class::Digit);
    if slash > from && on(t, slash, '/') && slash + 1 < end <= slash + 4 && on(
        t,
        after(t, end),
        ']',
    ) {
        Some((from, end))
    } else {
        None
    }
}

pub open spec fn bound(t: Seq<char>, i: int) -> Option<int> {
    if quote(t, i) {
        string(t, i)
    } else {
        past(t, some_run(t, i, Class::Bound))
    }
}

/// `"(" , string , ")"`, a call after its name. Which function it names, and
/// how many arguments of what kind it takes, is the checks'.
#[verifier::opaque]
pub open spec fn call(t: Seq<char>, i: int) -> Option<int> {
    match lit(t, i, '(') {
        Some(e) => arguments(t, e),
        None => None,
    }
}

pub open spec fn arguments(t: Seq<char>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, ')') {
        lit(t, i, ')')
    } else {
        match argument(t, i) {
            Some(e) => {
                let next = if on(t, e, ',') {
                    after(t, e + 1)
                } else {
                    e
                };
                if !ahead(t, i, next) || on(t, e, ',') && on(t, next, ')') {
                    None
                } else {
                    arguments(t, next)
                }
            },
            None => None,
        }
    }
}

pub open spec fn argument(t: Seq<char>, i: int) -> Option<int> {
    if quote(t, i) {
        string(t, i)
    } else {
        past(t, some_run(t, i, Class::Bare))
    }
}

/// `"IN" , string , [ "." , string ]`, a lookup after its field.
#[verifier::opaque]
pub open spec fn context_term(t: Seq<char>, i: int) -> Option<int> {
    match keyword(t, i, "in"@) {
        Some(table) => match string(t, table) {
            Some(e) => match lit(t, e, '.') {
                Some(column) => string(t, column),
                None => Some(e),
            },
            None => None,
        },
        None => None,
    }
}

// ---- The statements
/// Whether a statement ends at `i`.
pub open spec fn statement_end(t: Seq<char>, i: int) -> bool {
    i >= t.len() || on(t, i, '|') || on(t, i, ']')
}

/// `advanced = clauses , { "|" , statement }`.
pub open spec fn advanced(t: Seq<char>, i: int) -> Option<int>
    decreases left(t, i),
{
    match statement(t, i) {
        Some(e) => match lit(t, e, '|') {
            Some(next) => if ahead(t, i, next) {
                advanced(t, next)
            } else {
                None
            },
            None => Some(e),
        },
        None => None,
    }
}

/// `statement = foreach | clauses`.
#[verifier::opaque]
pub open spec fn statement(t: Seq<char>, i: int) -> Option<int> {
    match keyword(t, i, "foreach"@) {
        Some(e) => foreach(t, e),
        None => clauses(t, i, Last::Nothing),
    }
}

/// `field , "[" , clauses , "]" , [ limit ]`, a `foreach` after its keyword.
#[verifier::opaque]
pub open spec fn foreach(t: Seq<char>, i: int) -> Option<int> {
    match then(t, column_name(t, i), '[') {
        Some(body) => if word_at(t, body, "foreach"@) {
            None
        } else {
            match then(t, clauses(t, body, Last::Nothing), ']') {
                Some(e) => match keyword(t, e, "limit"@) {
                    Some(count) => positive(t, count),
                    None => Some(e),
                },
                None => None,
            }
        },
        None => None,
    }
}

/// The clauses of a statement from `i`, after `last`.
pub open spec fn clauses(t: Seq<char>, i: int, last: Last) -> Option<int>
    decreases left(t, i),
{
    if statement_end(t, i) {
        if last is Nothing {
            None
        } else {
            Some(i)
        }
    } else {
        match clause(t, i, last) {
            Some((e, now)) => if ahead(t, i, e) {
                clauses(t, e, now)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `end` of a clause that `now` names.
pub open spec fn ended(end: Option<int>, now: Last) -> Option<(int, Last)> {
    match end {
        Some(e) => Some((e, now)),
        None => None,
    }
}

/// One clause at `i`, after `last`.
#[verifier::opaque]
pub open spec fn clause(t: Seq<char>, i: int, last: Last) -> Option<(int, Last)> {
    if let Some(e) = keyword(t, i, "select"@) {
        ended(selection(t, e), Last::Other)
    } else if let Some(e) = keyword(t, i, "from"@) {
        ended(alias(t, e), Last::From)
    } else if let Some(e) = keyword(t, i, "where"@) {
        ended(filter(t, e), Last::Other)
    } else if let Some(e) = keyword(t, i, "as"@) {
        ended(alias(t, e), Last::Other)
    } else if let Some(e) = keyword(t, i, "group-by"@) {
        ended(names(t, e, false), Last::Other)
    } else if let Some(e) = keyword(t, i, "order-by"@) {
        ended(names(t, e, true), Last::Other)
    } else if let Some(e) = keyword(t, i, "limit"@) {
        ended(positive(t, e), Last::Other)
    } else if last is Other {
        None
    } else {
        ended(filter(t, i), Last::Other)
    }
}

/// `filter`, in a statement: a clause ends it.
#[verifier::opaque]
pub open spec fn filter(t: Seq<char>, i: int) -> Option<int> {
    or_expr(t, i, true)
}

/// What `SELECT` takes: `[ "DISTINCT" ] , columns`.
#[verifier::opaque]
pub open spec fn selection(t: Seq<char>, i: int) -> Option<int> {
    columns(
        t,
        match keyword(t, i, "distinct"@) {
            Some(first) => first,
            None => i,
        },
    )
}

/// `column , { "," , column }`.
pub open spec fn columns(t: Seq<char>, i: int) -> Option<int>
    decreases left(t, i),
{
    match column(t, i) {
        Some(e) => match lit(t, e, ',') {
            Some(next) => if ahead(t, i, next) {
                columns(t, next)
            } else {
                None
            },
            None => Some(e),
        },
        None => None,
    }
}

/// `column = ( "*" | field | aggregate | extract ) , [ "AS" , name ]`.
#[verifier::opaque]
pub open spec fn column(t: Seq<char>, i: int) -> Option<int> {
    match selected(t, i) {
        Some(e) => match keyword(t, e, "as"@) {
            Some(name) => alias(t, name),
            None => Some(e),
        },
        None => None,
    }
}

/// `"*" | field | aggregate | extract`.
#[verifier::opaque]
pub open spec fn selected(t: Seq<char>, i: int) -> Option<int> {
    if on(t, i, '*') {
        lit(t, i, '*')
    } else {
        match column_end(t, i) {
            Some(e) => match lit(t, after(t, e), '(') {
                Some(next) => if is(t, i, e, "rgx_extract"@) {
                    if on(t, next, ')') {
                        // No argument, which the checks report.
                        lit(t, next, ')')
                    } else {
                        extracted(t, next)
                    }
                } else {
                    aggregated(t, next)
                },
                None => Some(after(t, e)),
            },
            None => None,
        }
    }
}

/// The arguments of `RGX_EXTRACT`, fields and strings, then `)`. How many of
/// each, and in which order, is the checks'.
#[verifier::opaque]
pub open spec fn extracted(t: Seq<char>, i: int) -> Option<int>
    decreases left(t, i),
{
    let argument = if quote(t, i) {
        string(t, i)
    } else {
        column_name(t, i)
    };
    match argument {
        Some(e) => match lit(t, e, ',') {
            Some(next) => if ahead(t, i, next) {
                extracted(t, next)
            } else {
                None
            },
            None => lit(t, e, ')'),
        },
        None => None,
    }
}

/// `( field | "*" ) , ")"`. After a comma, which the checks report, all up to
/// the `)` is passed over.
#[verifier::opaque]
pub open spec fn aggregated(t: Seq<char>, i: int) -> Option<int> {
    let argument = if on(t, i, '*') {
        lit(t, i, '*')
    } else {
        column_name(t, i)
    };
    match argument {
        Some(e) => if on(t, e, ',') {
            lit(t, run(t, e, Class::Skipped), ')')
        } else {
            lit(t, e, ')')
        },
        None => None,
    }
}

/// `field , { "," , field }`, each with `[ "ASC" | "DESC" ]` when `ordered`.
#[verifier::opaque]
pub open spec fn names(t: Seq<char>, i: int, ordered: bool) -> Option<int>
    decreases left(t, i),
{
    match column_name(t, i) {
        Some(name) => {
            let e = if !ordered {
                name
            } else if let Some(e) = keyword(t, name, "asc"@) {
                e
            } else if let Some(e) = keyword(t, name, "desc"@) {
                e
            } else {
                name
            };
            match lit(t, e, ',') {
                Some(next) => if ahead(t, i, next) {
                    names(t, next, ordered)
                } else {
                    None
                },
                None => Some(e),
            }
        },
        None => None,
    }
}

// ---- The query
/// Whether the query at `i` is in the advanced form: it opens with `SELECT`,
/// `WHERE`, `FROM` or `FOREACH`, or a sign of a statement stands outside
/// strings and brackets.
pub open spec fn is_advanced(t: Seq<char>, i: int) -> bool {
    word_at(t, i, "select"@) || word_at(t, i, "where"@) || word_at(t, i, "from"@) || word_at(
        t,
        i,
        "foreach"@,
    ) || signs(t, 0, 0)
}

/// Whether a sign of a statement stands at `i` or after it, `depth` brackets
/// deep at `i`. A string that does not end hides what follows it.
pub open spec fn signs(t: Seq<char>, i: int, depth: int) -> bool
    decreases left(t, i),
{
    if !(0 <= i < t.len()) {
        false
    } else if quote(t, i) {
        match string_end(t, i) {
            Some(e) => ahead(t, i, e) && signs(t, e, depth),
            None => false,
        }
    } else if on(t, i, '(') || on(t, i, '[') || on(t, i, '{') {
        signs(t, i + 1, depth + 1)
    } else if on(t, i, ')') || on(t, i, ']') || on(t, i, '}') {
        signs(t, i + 1, depth - 1)
    } else {
        depth == 0 && sign(t, i) || signs(t, i + 1, depth)
    }
}

/// Whether a sign of a statement is at `i`: `|`, or, where no word goes on,
/// `GROUP-BY`, `ORDER-BY`, a trailing `LIMIT <n>` or a statement's `AS <name>`.
pub open spec fn sign(t: Seq<char>, i: int) -> bool {
    on(t, i, '|') || (i == 0 || !runs_on(t[i - 1])) && (hyphen_word(t, i) || trailing_limit(t, i)
        || i > 0 && statement_alias(t, i))
}

/// `LIMIT <n>`, then the text's end.
pub open spec fn trailing_limit(t: Seq<char>, i: int) -> bool {
    let word = i + "limit"@.len();
    let count = after(t, word);
    let end = run(t, count, Class::Digit);
    starts(t, i, "limit"@) && count > word && end > count && after(t, end) == t.len()
}

/// `AS <name>`, then the text's end, a `|`, `GROUP-BY`, `ORDER-BY` or `LIMIT`.
pub open spec fn statement_alias(t: Seq<char>, i: int) -> bool {
    let word = i + "as"@.len();
    let name = after(t, word);
    let end = run(t, name + 1, Class::Name);
    let next = after(t, end);
    starts(t, i, "as"@) && name > word && name_start(t, name) && (next >= t.len() || on(
        t,
        next,
        '|',
    ) || next > end && (hyphen_word(t, next) || word_at(t, next, "limit"@)))
}

/// Whether the query starts with a `/`, which is not read further: the checks
/// report it.
pub open spec fn slash(t: Seq<char>) -> bool {
    on(t, after(t, 0), '/')
}

/// `advanced | filter`, or nothing: whether the grammar accepts `t`.
pub open spec fn accepts(t: Seq<char>) -> bool {
    let i = after(t, 0);
    let end = if is_advanced(t, i) {
        advanced(t, i)
    } else {
        or_expr(t, i, false)
    };
    i == t.len() || !slash(t) && end == Some(t.len() as int)
}

} // verus!
