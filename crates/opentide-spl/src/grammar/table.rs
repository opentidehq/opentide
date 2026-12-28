//! The commands of fields and rows: `table`, `fields`, `rename`, `dedup`, `sort`, `head`, `tail`,
//! `rex`, `fillnull`, `mvexpand` and `makemv`. What they share with others is in [`super::words`].
//!
//! Splunk cuts their arguments at blanks and commas, so a name is every token up to one: `sum(b)`,
//! `a>b` and `count(eval(a=1))` name fields. A comma separates and says nothing else: one more, or
//! one at an end, is skipped.
//!
//! Which option a command takes, what a number may be and that no field is named twice, the grammar
//! does not say: `crate::arguments` does.

use super::words::{
    call, comma_run, command_option, field, keyword, lone_quote, name, name_end, option,
    option_value, quoted_name, stage_end,
};
use super::{ahead, exactly, expr, left, lower, name_or_call, on, onward, spells, starts, word};
use crate::parser::expr::OR;
use crate::parser::table::{INSIDE, NAME, NO, PATTERN, RENAMED};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Tok, touching};
use vstd::prelude::*;

verus! {

// ---- The commands' names
/// Whether `text` names a command of this module, in any case.
pub open spec fn named(text: Seq<char>) -> bool {
    spells(text, "table"@) || spells(text, "fields"@) || spells(text, "rename"@) || spells(
        text,
        "dedup"@,
    ) || spells(text, "sort"@) || spells(text, "head"@) || spells(text, "tail"@) || spells(
        text,
        "rex"@,
    ) || spells(text, "fillnull"@) || spells(text, "mvexpand"@) || spells(text, "makemv"@)
}

// ---- Words that run on
/// Where token `i` may be glued into a word: from [`NAME`], in any; from [`RENAMED`], in a name of
/// `rename`, which alone may hold a `=`; from [`PATTERN`], in a pattern without quotes; from
/// [`INSIDE`], in parentheses alone; [`NO`] for what ends every word: a comma, `|`, a bracket, `)`.
pub open spec fn glue(t: Seq<Tok>, i: int) -> u8 {
    if lone_quote(t, i) || on(t, i, K::IDENT) || on(t, i, K::FIELD_WORD) || on(
        t,
        i,
        K::NUMBER_TOKEN,
    ) || on(t, i, K::SEARCH_WORD_TOKEN) || on(t, i, K::CALL_WORD) || on(t, i, K::GLOB_TOKEN) || on(
        t,
        i,
        K::DYNAMIC_NAME,
    ) || on(t, i, K::TOKEN_NAME) || on(t, i, K::TEMPLATE_NAME) || on(t, i, K::LT) || on(t, i, K::GT)
        || on(t, i, K::LT_GT) || on(t, i, K::BANG) || on(t, i, K::BANG_TILDE) || on(t, i, K::PLUS)
        || on(t, i, K::MINUS) || on(t, i, K::STAR) || on(t, i, K::SLASH) || on(t, i, K::PERCENT)
        || on(t, i, K::DOT) {
        NAME
    } else if on(t, i, K::EQ) || on(t, i, K::EQ2) || on(t, i, K::NE) || on(t, i, K::LE) || on(
        t,
        i,
        K::GE,
    ) || on(t, i, K::EQ_GT) || on(t, i, K::EQ_LT) || on(t, i, K::PREFIX_FIELD) {
        RENAMED
    } else if on(t, i, K::STRING_TOKEN) {
        PATTERN
    } else if on(t, i, K::MACRO_TOKEN) || on(t, i, K::TERM_TEXT_TOKEN) {
        INSIDE
    } else {
        NO
    }
}

/// Whether token `i` goes on with a word that takes what is glued up to `most`, inside `depth`
/// parentheses.
pub open spec fn goes_on(t: Seq<Tok>, i: int, depth: int, most: u8) -> bool {
    on(t, i, K::L_PAREN) || (if depth > 0 {
        on(t, i, K::R_PAREN) || glue(t, i) != NO
    } else {
        glue(t, i) != NO && glue(t, i) <= most
    })
}

/// `depth`, past token `i`: a `)` with none open counts for nothing.
pub open spec fn deeper(t: Seq<Tok>, i: int, depth: int) -> int {
    if on(t, i, K::L_PAREN) {
        depth + 1
    } else if on(t, i, K::R_PAREN) && depth > 0 {
        depth - 1
    } else {
        depth
    }
}

/// Where a word that goes to token `i` at least ends: at the first token that does not touch it or
/// does not go on with it. A parenthesis it opened must be closed there: Splunk takes `sum(a b)` for
/// the two words `sum(a` and `b)`, which nobody means.
pub open spec fn run_on(t: Seq<Tok>, i: int, depth: int, most: u8) -> Option<int>
    decreases t.len() - i,
{
    if 0 <= i < t.len() && touching(t, i - 1) && goes_on(t, i, depth, most) {
        run_on(t, i + 1, deeper(t, i, depth), most)
    } else if depth == 0 {
        Some(i)
    } else {
        None
    }
}

/// Where the word that starts at token `i` ends, whatever that token is.
pub open spec fn run(t: Seq<Tok>, i: int, most: u8) -> Option<int> {
    run_on(t, i + 1, deeper(t, i, 0), most)
}

// ---- Fields
/// Whether a field starts at token `i`: a name, a wildcard, a string or a macro.
pub open spec fn field_at(t: Seq<Tok>, i: int) -> bool {
    field(t, i) || on(t, i, K::GLOB_TOKEN) || on(t, i, K::STRING_TOKEN) || on(t, i, K::MACRO_TOKEN)
}

/// `FIELD | GLOB | STRING | MACRO`, the first two with what is glued to them.
pub open spec fn field_name(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::STRING_TOKEN) || on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else if field(t, i) || on(t, i, K::GLOB_TOKEN) {
        run(t, i, NAME)
    } else {
        None
    }
}

/// `("," | field)*`: where they end, and whether there was a field, `any` of them before.
pub open spec fn fields(t: Seq<Tok>, i: int, any: bool) -> Option<(int, bool)>
    decreases left(t, i),
{
    if on(t, i, K::COMMA) {
        fields(t, i + 1, any)
    } else if field_at(t, i) {
        match field_name(t, i) {
            Some(e) => if ahead(t, i, e) {
                fields(t, e, true)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some((i, any))
    }
}

/// `"table" fields`, at least one.
pub open spec fn table(t: Seq<Tok>, i: int) -> Option<int> {
    match fields(t, i + 1, false) {
        Some((e, any)) => if any {
            Some(e)
        } else {
            None
        },
        None => None,
    }
}

/// `"fields" ("-" | "+")? fields`.
pub open spec fn fields_command(t: Seq<Tok>, i: int) -> Option<int> {
    let start = if on(t, i + 1, K::MINUS) || on(t, i + 1, K::PLUS) {
        i + 2
    } else {
        i + 1
    };
    match fields(t, start, false) {
        Some((e, _)) => Some(e),
        None => None,
    }
}

// ---- `rename`
/// Whether a name that `rename` takes starts at token `i`. `dst=` is one, which `tstats` makes.
pub open spec fn renamed_at(t: Seq<Tok>, i: int) -> bool {
    field_at(t, i) || on(t, i, K::PREFIX_FIELD)
}

/// `MACRO | (FIELD | GLOB | "dst=" | STRING) glued`: a quoted name runs on too, `"Processes".*`.
pub open spec fn renamed(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else if renamed_at(t, i) {
        run(t, i, RENAMED)
    } else {
        None
    }
}

/// Whether token `i` ends its word: `as"b"` is one word, and no `as`. A macro may start with a blank.
pub open spec fn ends_word(t: Seq<Tok>, i: int) -> bool {
    !touching(t, i) || on(t, i + 1, K::COMMA) || on(t, i + 1, K::MACRO_TOKEN) || stage_end(t, i + 1)
}

/// Whether the arrow `->` stands at token `i`, as a word of its own.
pub open spec fn arrow(t: Seq<Tok>, i: int) -> bool {
    0 <= i < t.len() && t[i].text == "-"@ && on(t, i + 1, K::GT) && touching(t, i) && ends_word(
        t,
        i + 1,
    )
}

/// How many tokens separate the two names at token `i`: `"as" | "to"`, in any case, or `"->"`; 0
/// where nothing does.
pub open spec fn separator(t: Seq<Tok>, i: int) -> int {
    if (keyword(t, i, "as"@) || keyword(t, i, "to"@)) && ends_word(t, i) {
        1
    } else if arrow(t, i) {
        2
    } else {
        0
    }
}

/// `renamed ","* separator ","* renamed`. A macro may stand for all of it.
pub open spec fn renaming(t: Seq<Tok>, i: int) -> Option<int> {
    match renamed(t, i) {
        Some(e) => {
            let s = comma_run(t, e);
            if separator(t, s) > 0 {
                renamed(t, comma_run(t, s + separator(t, s)))
            } else if on(t, i, K::MACRO_TOKEN) {
                Some(s)
            } else {
                None
            }
        },
        None => None,
    }
}

/// `(","* renaming)* ","*`, `any` of them before: at least one.
pub open spec fn renamings(t: Seq<Tok>, i: int, any: bool) -> Option<int>
    decreases left(t, i),
{
    let j = comma_run(t, i);
    if renamed_at(t, j) {
        match renaming(t, j) {
            Some(e) => if ahead(t, i, e) {
                renamings(t, e, true)
            } else {
                None
            },
            None => None,
        }
    } else if any {
        Some(j)
    } else {
        None
    }
}

// ---- `dedup` and `sort`
/// Whether `keepevents`, `keepempty` or `consecutive` is at token `i`: in lower case, or in any with
/// its `=`.
pub open spec fn dedup_option_at(t: Seq<Tok>, i: int) -> bool {
    exactly(t, i, "keepevents"@) || exactly(t, i, "keepempty"@) || exactly(t, i, "consecutive"@)
        || option(t, i) && (word(t, i, "keepevents"@) || word(t, i, "keepempty"@) || word(
        t,
        i,
        "consecutive"@,
    ))
}

/// `KEYWORD "=" (name ("(" list? ")")? | NUMBER | "STRING")`, at the keyword.
pub open spec fn dedup_option(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !on(t, i + 1, K::EQ) {
        None
    } else {
        dedup_value(t, i + 2)
    }
}

/// The value after that `=`.
pub open spec fn dedup_value(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::IDENT) {
        name_or_call(t, i)
    } else if on(t, i, K::NUMBER_TOKEN) || quoted_name(t, i) {
        Some(i + 1)
    } else {
        None
    }
}

/// `("," | option | NUMBER | field)*`, up to `sortby`: at least one field. The first number is the
/// count, when no field is before it; any other names a field. `counted` says that the count was
/// there, `any` that a field was.
pub open spec fn dedup_fields(t: Seq<Tok>, i: int, counted: bool, any: bool) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on(t, i, K::COMMA) {
        dedup_fields(t, i + 1, counted, any)
    } else if dedup_option_at(t, i) {
        match dedup_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                dedup_fields(t, e, counted, any)
            } else {
                None
            },
            None => None,
        }
    } else if !counted && !any && on(t, i, K::NUMBER_TOKEN) {
        dedup_fields(t, i + 1, true, any)
    } else if field_at(t, i) && !word(t, i, "sortby"@) {
        match field_name(t, i) {
            Some(e) => if ahead(t, i, e) {
                dedup_fields(t, e, counted, true)
            } else {
                None
            },
            None => None,
        }
    } else if any {
        Some(i)
    } else {
        None
    }
}

/// Whether a key's type and its parenthesis are at token `i`: `num(`. Any other name with a
/// parenthesis is a field's: `sort sum(b)`.
pub open spec fn typed(t: Seq<Tok>, i: int) -> bool {
    call(t, i) && touching(t, i) && (word(t, i, "auto"@) || word(t, i, "num"@) || word(t, i, "str"@)
        || word(t, i, "ip"@))
}

/// A key's type is a name, as every field is.
pub proof fn lemma_typed_is_a_field(t: Seq<Tok>, i: int)
    requires
        typed(t, i),
    ensures
        field(t, i),
{
    reveal(spells);
    reveal_strlit("auto");
    reveal_strlit("num");
    reveal_strlit("str");
    reveal_strlit("ip");
    reveal_strlit("AND");
    reveal_strlit("OR");
    reveal_strlit("NOT");
    let low = |c: char| lower(c);
    assert("auto"@.map_values(low)[0] == 'a' && "auto"@.map_values(low)[1] == 'u');
    assert("num"@.map_values(low)[0] == 'n' && "num"@.map_values(low)[1] == 'u');
    assert("str"@.map_values(low)[0] == 's');
    assert("ip"@.map_values(low)[0] == 'i');
    assert("AND"@.map_values(low)[0] == 'a' && "AND"@.map_values(low)[1] == 'n');
    assert("OR"@.map_values(low)[0] == 'o');
    assert("NOT"@.map_values(low)[0] == 'n' && "NOT"@.map_values(low)[1] == 'o');
}

/// `name "(" list? ")" | FIELD glued | "STRING"`.
pub open spec fn key(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if typed(t, i) {
        name_or_call(t, i)
    } else if field(t, i) {
        run(t, i, NAME)
    } else if quoted_name(t, i) {
        Some(i + 1)
    } else {
        None
    }
}

/// Whether a sign is at token `i`.
pub open spec fn signed(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::PLUS) || on(t, i, K::MINUS)
}

/// Whether a key, with its sign or without, starts at token `i`.
pub open spec fn key_at(t: Seq<Tok>, i: int) -> bool {
    signed(t, i) || field(t, i) || quoted_name(t, i)
}

/// `(("+" | "-") ","*)? key`.
pub open spec fn signed_key(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if signed(t, i) {
        if ahead(t, i, comma_run(t, i + 1)) {
            key(t, comma_run(t, i + 1))
        } else {
            None
        }
    } else {
        key(t, i)
    }
}

/// One term of `sortby`: an option of `dedup` once a key was there, or a key.
pub open spec fn sort_term(t: Seq<Tok>, i: int, any: bool) -> Option<int>
    decreases left(t, i), 3nat,
{
    if any && dedup_option_at(t, i) {
        dedup_option(t, i)
    } else if key_at(t, i) {
        signed_key(t, i)
    } else {
        None
    }
}

/// `("," | option | signed_key)*`, after `sortby`: a key first, `any` of which were before.
pub open spec fn sortby(t: Seq<Tok>, i: int, any: bool) -> Option<int>
    decreases left(t, i), 4nat,
{
    if on(t, i, K::COMMA) {
        sortby(t, i + 1, any)
    } else if any && dedup_option_at(t, i) || key_at(t, i) {
        match sort_term(t, i, any) {
            Some(e) => if ahead(t, i, e) {
                sortby(t, e, true)
            } else {
                None
            },
            None => None,
        }
    } else if any {
        Some(i)
    } else {
        None
    }
}

/// `("sortby" sortby)?`.
pub open spec fn sorted_by(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    if word(t, i, "sortby"@) {
        sortby(t, i + 1, false)
    } else {
        Some(i)
    }
}

/// `"dedup" dedup_fields ("sortby" sortby)?`.
pub open spec fn dedup(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 6nat,
{
    match dedup_fields(t, i + 1, false, false) {
        Some(e) => if ahead(t, i, e) {
            sorted_by(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `("," | option)*`.
pub open spec fn options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    if on(t, i, K::COMMA) {
        options(t, i + 1)
    } else if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                options(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// Whether `desc` or `d` is at token `i`, in any case: after a key it turns the order.
pub open spec fn turns(t: Seq<Tok>, i: int) -> bool {
    keyword(t, i, "desc"@) || keyword(t, i, "d"@)
}

/// `("," | option | NUMBER | signed_key)* (("desc" | "d") options)?`: at least one key. The number is
/// the count as in [`dedup_fields`].
pub open spec fn sort(t: Seq<Tok>, i: int, counted: bool, any: bool) -> Option<int>
    decreases left(t, i), 8nat,
{
    if on(t, i, K::COMMA) {
        sort(t, i + 1, counted, any)
    } else if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                sort(t, e, counted, any)
            } else {
                None
            },
            None => None,
        }
    } else if !counted && !any && on(t, i, K::NUMBER_TOKEN) {
        sort(t, i + 1, true, any)
    } else if any && turns(t, i) {
        options(t, i + 1)
    } else if key_at(t, i) {
        match signed_key(t, i) {
            Some(e) => if ahead(t, i, e) {
                sort(t, e, counted, true)
            } else {
                None
            },
            None => None,
        }
    } else if any {
        Some(i)
    } else {
        None
    }
}

// ---- `head` and `tail`
/// Whether an option of `head` is at token `i`. Another name with a `=` is a comparison.
pub open spec fn head_option_at(t: Seq<Tok>, i: int) -> bool {
    option(t, i) && (word(t, i, "limit"@) || word(t, i, "null"@) || word(t, i, "keeplast"@))
}

/// `name "=" value`, the value a name alone where it is one: in `null=t (x > 5)` the parenthesis is
/// the condition, and in `offset_field=o (?<n>.)` the pattern.
pub open spec fn word_option(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    let v = name_end(t, i) + 1;
    if v <= i {
        None
    } else if name(t, v) {
        Some(name_end(t, v))
    } else {
        option_value(t, v)
    }
}

/// Whether the number at token `i` is the count of `head`: not where it starts a condition, as in
/// `head 5 > a` and `head 1. > 0`.
pub open spec fn counts(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::NUMBER_TOKEN) && !on(t, i + 1, K::GT) && !(on(t, i + 1, K::DOT) && touching(t, i))
}

/// `("," | option)* (NUMBER | expr)? ("," | option)*`: `until` once the number or the condition was
/// there.
pub open spec fn head(t: Seq<Tok>, i: int, until: bool) -> Option<int>
    decreases left(t, i), 21nat,
{
    if on(t, i, K::COMMA) {
        head(t, i + 1, until)
    } else if head_option_at(t, i) {
        match word_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                head(t, e, until)
            } else {
                None
            },
            None => None,
        }
    } else if until || stage_end(t, i) {
        Some(i)
    } else if counts(t, i) {
        head(t, i + 1, true)
    } else if starts(t, i) {
        match expr(t, i, OR as int) {
            Some(e) => if ahead(t, i, e) {
                head(t, e, true)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `"tail" ","* ("limit" "=" value | NUMBER)? ","*`.
pub open spec fn tail(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    let j = comma_run(t, i + 1);
    if word(t, j, "limit"@) && option(t, j) {
        if i <= j {
            match command_option(t, j) {
                Some(e) => Some(comma_run(t, e)),
                None => None,
            }
        } else {
            None
        }
    } else if on(t, j, K::NUMBER_TOKEN) {
        Some(comma_run(t, j + 1))
    } else {
        Some(j)
    }
}

// ---- `rex`
/// `"field" "=" (name glued | STRING)`, at the word.
pub open spec fn rex_field(t: Seq<Tok>, i: int) -> Option<int> {
    let v = name_end(t, i) + 1;
    if name(t, v) || on(t, v, K::GLOB_TOKEN) {
        run(t, v, NAME)
    } else if on(t, v, K::STRING_TOKEN) {
        Some(v + 1)
    } else {
        None
    }
}

/// Whether an option of `rex` is at token `i`, beside `field`. Another name with a `=` is a pattern:
/// `rex user="(?<name>.*)"`.
pub open spec fn rex_option_at(t: Seq<Tok>, i: int) -> bool {
    option(t, i) && (word(t, i, "mode"@) || word(t, i, "max_match"@) || word(t, i, "offset_field"@))
}

/// Whether a pattern starts at token `i`: a string, or a word of nearly any characters.
pub open spec fn pattern_at(t: Seq<Tok>, i: int) -> bool {
    goes_on(t, i, 0, PATTERN)
}

/// `("," | field | option | pattern)*`: one pattern, `any` once it was there.
pub open spec fn rex(t: Seq<Tok>, i: int, any: bool) -> Option<int>
    decreases left(t, i), 8nat,
{
    if on(t, i, K::COMMA) {
        rex(t, i + 1, any)
    } else if option(t, i) && word(t, i, "field"@) {
        match rex_field(t, i) {
            Some(e) => if ahead(t, i, e) {
                rex(t, e, any)
            } else {
                None
            },
            None => None,
        }
    } else if rex_option_at(t, i) {
        match word_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                rex(t, e, any)
            } else {
                None
            },
            None => None,
        }
    } else if !any && pattern_at(t, i) {
        match run(t, i, PATTERN) {
            Some(e) => if ahead(t, i, e) {
                rex(t, e, true)
            } else {
                None
            },
            None => None,
        }
    } else if any {
        Some(i)
    } else {
        None
    }
}

// ---- `fillnull`, `mvexpand` and `makemv`
/// `("," | option | field)*`.
pub open spec fn fillnull(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    if on(t, i, K::COMMA) {
        fillnull(t, i + 1)
    } else if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                fillnull(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if field_at(t, i) {
        match field_name(t, i) {
            Some(e) => if ahead(t, i, e) {
                fillnull(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `FIELD glued | STRING`.
pub open spec fn expanded(t: Seq<Tok>, i: int) -> Option<int> {
    if field(t, i) {
        run(t, i, NAME)
    } else if on(t, i, K::STRING_TOKEN) {
        Some(i + 1)
    } else {
        None
    }
}

/// `"(" expanded ")"` at token `i`, with no blank inside: Splunk takes `( a )` for three words.
pub open spec fn enclosed(t: Seq<Tok>, i: int) -> Option<int> {
    match expanded(t, i + 1) {
        Some(e) => if touching(t, i) && on(t, e, K::R_PAREN) && touching(t, e - 1) {
            Some(e + 1)
        } else {
            None
        },
        None => None,
    }
}

/// `expanded | enclosed`.
pub open spec fn expansion(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::L_PAREN) {
        enclosed(t, i)
    } else {
        expanded(t, i)
    }
}

/// `(expanded | enclosed) options`.
pub open spec fn expanded_options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 9nat,
{
    match onward(i, expansion(t, i)) {
        Some(e) => options(t, e),
        None => None,
    }
}

/// `"mvexpand" options (expanded | enclosed) options`.
pub open spec fn mvexpand(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 10nat,
{
    match options(t, i + 1) {
        Some(j) => if ahead(t, i, j) {
            expanded_options(t, j)
        } else {
            None
        },
        None => None,
    }
}

/// Whether `delim` is at token `i`: in lower case, or in any with its `=`.
pub open spec fn delim_at(t: Seq<Tok>, i: int) -> bool {
    exactly(t, i, "delim"@) || word(t, i, "delim"@) && option(t, i)
}

/// `("," | "delim" "=" value | option)*`.
pub open spec fn makemv_options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    if on(t, i, K::COMMA) {
        makemv_options(t, i + 1)
    } else if delim_at(t, i) || option(t, i) {
        match if !delim_at(t, i) {
            command_option(t, i)
        } else if on(t, i + 1, K::EQ) {
            option_value(t, i + 2)
        } else {
            None
        } {
            Some(e) => if ahead(t, i, e) {
                makemv_options(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `"makemv" makemv_options (FIELD glued | "STRING") makemv_options`.
pub open spec fn makemv(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 9nat,
{
    match makemv_options(t, i + 1) {
        Some(j) => match if field(t, j) {
            run(t, j, NAME)
        } else if quoted_name(t, j) {
            Some(j + 1)
        } else {
            None
        } {
            Some(e) => if ahead(t, i, e) {
                makemv_options(t, e)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

// ---- The command
/// The command at token `i`, a name of this module.
pub open spec fn command(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 22nat,
{
    if word(t, i, "table"@) {
        table(t, i)
    } else if word(t, i, "fields"@) {
        fields_command(t, i)
    } else if word(t, i, "rename"@) {
        renamings(t, i + 1, false)
    } else if word(t, i, "dedup"@) {
        dedup(t, i)
    } else if word(t, i, "sort"@) {
        sort(t, i + 1, false, false)
    } else if word(t, i, "head"@) {
        head(t, i + 1, false)
    } else if word(t, i, "tail"@) {
        tail(t, i)
    } else if word(t, i, "rex"@) {
        rex(t, i + 1, false)
    } else if word(t, i, "fillnull"@) {
        fillnull(t, i + 1)
    } else if word(t, i, "mvexpand"@) {
        mvexpand(t, i)
    } else if word(t, i, "makemv"@) {
        makemv(t, i)
    } else {
        None
    }
}

} // verus!
