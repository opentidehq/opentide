//! What is meant by the calls that make a text of texts or take one apart (#5243): `strcat`,
//! `strcat_delim`, `split`, `substring`, `replace_string`, `replace_regex`, `trim` and `extract`, and for which
//! arguments the proof covers a call of them.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Env, Fate, Scope, Stop, each};
use opentide_semantics::function::{all_texts, call, function};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::text::{fits, joined};
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

use super::arithmetic::{all_worth, constants_in, types_in};
use super::chosen_values::{choice_named, is_call, is_column, is_literal, types_said, values_said};
use super::frame::{asked, covered, goes_on, is_converted, ready, settles_its_list, values_of};
use super::json_path::reads_path;
use super::list_slice::{is_a_slice, list_cut, one_list, told_apart};
use super::meaning::calls::{
    as_texts, builtin, builtin_type, delimiting, extracted, extracted_all, extracted_dynamic,
    joined_all, joining, odd_rewrite, path_said, path_steps, replaced_pattern, split_text,
    substring, swapped_all, trimmed, typed_by,
};
use super::meaning::texts::text_of;
use super::meaning::values::{as_written, asks, converted, mapped, of_all};
use super::meaning::{self, Asked, constant, loose};
use super::own::is_counted;
use super::parted::is_single;
use super::rows::no_constant;
use super::scalar::{Expressed, Row};
use super::texts::reads::{lemma_comes_all, texts};
use super::texts::regexes::{plain_pattern, trim_name};
use super::texts::{cut, flagged, groups_counted, mapped_text, may_skip, reads_group, short};
use super::tree::{Argument, Expr, Says};
use super::types::Type;
use super::wording::{Worded, Wording};
use super::{Kql, calls};
use crate::called::made_call;
use crate::form::{Constant, Term, Value as _};
use crate::made::plainly;
use crate::profile::RowsSay;
use crate::told::outcomes::drafts::lemma_wider_worth_any;
use crate::told::outcomes::{Comes, called, drawn, just, nothing_own, worth_any};
use crate::told::{lemma_each, value_in};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;

verus! {

// ------------------------------------------------------------------ which calls
/// What a name makes of so many texts.
pub(in crate::kql) open spec fn word_named(name: Text, n: nat) -> Option<Wording> {
    if n >= 1 && name == "strcat"@ {
        Some(Wording::Strcat)
    } else if n >= 3 && name == "strcat_delim"@ {
        Some(Wording::Delimited)
    } else if n == 2 && name == "split"@ {
        Some(Wording::Split)
    } else if n == 3 && name == "split"@ {
        Some(Wording::Part)
    } else if (n == 2 || n == 3) && name == "substring"@ {
        Some(Wording::Substring)
    } else if n == 3 && name == "replace_string"@ {
        Some(Wording::ReplaceString)
    } else if n == 3 && name == "replace_regex"@ {
        Some(Wording::ReplaceRegex)
    } else if n == 3 && name == "replace"@ {
        Some(Wording::Replace)
    } else if n == 2 && name == "trim"@ {
        Some(Wording::Trim(true, true))
    } else if n == 2 && name == "trim_start"@ {
        Some(Wording::Trim(true, false))
    } else if n == 2 && name == "trim_end"@ {
        Some(Wording::Trim(false, true))
    } else if n == 3 && name == "extract"@ {
        Some(Wording::Extract)
    } else if n == 2 && (name == "extract_all"@ || name == "extractall"@) {
        Some(Wording::ExtractAll)
    } else if n == 2 && (name == "extract_json"@ || name == "extractjson"@) {
        Some(Wording::ExtractJson)
    } else if n == 3 && name == "array_slice"@ {
        Some(Wording::Slice)
    } else {
        None
    }
}

/// Whether it is made of so many values.
pub(in crate::kql) open spec fn takes_so_many(word: Wording, n: nat) -> bool {
    match word {
        Wording::Strcat => n >= 1,
        Wording::Delimited => n >= 3,
        Wording::Split => n == 2,
        Wording::Part => n == 3,
        Wording::Trim(start, end) => n == 2 && (start || end),
        Wording::Substring => n == 2 || n == 3,
        Wording::ReplaceString
        | Wording::ReplaceRegex
        | Wording::Replace
        | Wording::Extract
        | Wording::Held => n == 3,
        Wording::ExtractAll | Wording::ExtractJson => n == 2,
        Wording::Slice => n == 3,
    }
}

/// The type of what it makes.
pub(in crate::kql) open spec fn word_type(word: Wording) -> Type {
    if word is Split || word is Part || word is ExtractAll || word is Held || word is Slice {
        Type::Dyn
    } else {
        Type::Str
    }
}

// ------------------------------------------------------------------ what each value is
/// What a value comes to as a text.
pub(in crate::kql) open spec fn said_text(q: Asked, v: Comes, ty: Type, c: Option<Value>) -> Comes {
    as_written(converted(q, v, ty, Type::Str), ty, Type::Str, c)
}

/// Each of some as a text.
pub(in crate::kql) open spec fn texts_said(
    q: Asked,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Seq<Comes> {
    Seq::new(args.len(), |i: int| said_text(q, args[i], types[i], consts[i]))
}

/// The text that the query writes, of a value of this type and constant.
pub(in crate::kql) open spec fn the_text(ty: Type, c: Option<Value>) -> Option<Text> {
    match c {
        Some(Value::Str(s)) if ty == Type::Str => Some(s),
        _ => None,
    }
}

/// The whole number that it writes, one of 64 bits.
pub(in crate::kql) open spec fn the_number(ty: Type, c: Option<Value>) -> Option<int> {
    match c {
        Some(Value::Int(n)) if (ty == Type::Long || ty == Type::Int) && fits(n) => Some(n),
        _ => None,
    }
}

/// How many characters `substring` is asked for, where the query writes it.
pub(in crate::kql) open spec fn the_count(types: Seq<Type>, consts: Seq<Option<Value>>) -> Option<
    int,
> {
    if types.len() == 3 {
        Some(the_number(types[2], consts[2])->0)
    } else {
        None
    }
}

/// The constants of some expressions.
pub(in crate::kql) open spec fn constants_said(q: Asked, of: Seq<Expr>) -> Seq<Option<Value>> {
    of.map_values(|one: Expr| constant(q, one))
}

/// Whether what the query settles is all that a value comes to.
pub(in crate::kql) open spec fn are_settled(args: Seq<Comes>, consts: Seq<Option<Value>>) -> bool {
    forall|i: int|
        0 <= i < args.len() ==> (consts[i] matches Some(c) ==> #[trigger] args[i] == just(c))
}

// ------------------------------------------------------------------ what is covered
/// Whether the proof covers such a call of these values. Each that is read as a text is always
/// one, and what shapes the answer (a delimiter, a pattern, a place) is written in the query.
pub(in crate::kql) open spec fn fits_word(
    q: Asked,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> bool {
    let said = texts_said(q, args, types, consts);
    let text = |i: int| the_text(types[i], consts[i]);
    &&& takes_so_many(word, args.len())
    &&& match word {
        Wording::Strcat => forall|i: int| 0 <= i < args.len() ==> texts(#[trigger] said[i]),
        Wording::Delimited => text(0) is Some && forall|i: int|
            1 <= i < args.len() ==> texts(#[trigger] said[i]),
        Wording::Split => texts(said[0]) && (text(1) matches Some(by) && by.len() > 0),
        // The part is read by the test that it is there and by the list of it.
        Wording::Part => {
            &&& texts(said[0])
            &&& text(1) matches Some(by) && by.len() > 0
            &&& the_number(types[2], consts[2]) matches Some(n) && (n == -1 || (n >= 0 && is_single(
                said[0],
            )))
        },
        // A module counts the characters of a text to its end by 32 bits.
        Wording::Substring => {
            &&& short(said[0])
            &&& the_number(types[1], consts[1]) matches Some(n) && n >= 0
            &&& args.len() == 3 ==> the_number(types[2], consts[2]) is Some
        },
        Wording::ReplaceString => {
            &&& texts(said[0]) && texts(said[1]) && texts(said[2])
            &&& text(1) matches Some(what) && what.len() > 0
        },
        Wording::ReplaceRegex => texts(said[0]) && text(1) is Some && (text(2) matches Some(new)
            && !odd_rewrite(new)),
        Wording::Replace => texts(said[2]) && text(0) is Some && (text(1) matches Some(new)
            && !odd_rewrite(new)),
        Wording::Trim(..) => texts(said[1]) && (text(0) matches Some(what) && plain_pattern(what)),
        Wording::Extract | Wording::Held => {
            &&& texts(said[2])
            &&& text(0) matches Some(pattern) && (the_number(types[1], consts[1]) matches Some(n)
                && 0 <= n && reads_group(pattern, n))
        },
        // A pattern with one group that takes part in every match, as far as
        // the code can tell.
        Wording::ExtractAll => {
            &&& texts(said[1])
            &&& text(0) matches Some(pattern) && !flagged(pattern) && groups_counted(pattern)
                == Some(1nat) && !may_skip(pattern)
        },
        Wording::ExtractJson => texts(said[1]) && (text(0) matches Some(path) && reads_path(path)),
        // The list is read by the test that it is one, for its length and to cut it.
        Wording::Slice => {
            &&& loose(types[0])
            &&& one_list(args[0])
            &&& consts[0] is Some ==> told_apart(consts[0])
            &&& the_number(types[1], consts[1]) matches Some(from) && (the_number(
                types[2],
                consts[2],
            ) matches Some(to) && is_a_slice(from, to))
        },
    }
}

/// Whether the proof covers a call of this name with these values.
#[verifier::opaque_outside_module]
pub(in crate::kql) open spec fn is_worded(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> bool {
    word_named(name, args.len()) matches Some(word) && fits_word(q, word, args, types, consts)
}

/// What such a call comes to.
pub(in crate::kql) open spec fn word_value(
    q: Asked,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Comes {
    let said = texts_said(q, args, types, consts);
    let text = |i: int| the_text(types[i], consts[i])->0;
    let number = |i: int| the_number(types[i], consts[i])->0;
    match word {
        Wording::Strcat => joined_all(said),
        Wording::Delimited => of_all(said, delimiting()),
        Wording::Split | Wording::Part => split_text(said[0], just(Value::Str(text(1))), args),
        Wording::Substring => cut(said[0], number(1), the_count(types, consts)),
        Wording::ReplaceString => swapped_all(said),
        Wording::ReplaceRegex => replaced_pattern(said[0], text(1), text(2)),
        Wording::Replace => replaced_pattern(said[2], text(0), text(1)),
        Wording::Trim(start, end) => trimmed(trim_name(start, end), text(0), said[1]),
        Wording::Extract => extracted(said[2], text(0), number(1) as nat),
        Wording::Held => extracted_dynamic(q, said[2], text(0), number(1) as nat),
        Wording::ExtractAll => extracted_all(said[1], text(0)),
        Wording::ExtractJson => path_said(q, said[1], path_steps(text(0).drop_first())->0),
        Wording::Slice => list_cut(args[0], types[0], consts[0] is Some, number(1), number(2)),
    }
}

/// Whether each constant among some terms is what its value comes to, and is one that the code
/// reads.
pub(in crate::kql) open spec fn are_read(all: Seq<(Term, Type)>) -> bool {
    forall|i: int| 0 <= i < all.len() ==> is_counted((#[trigger] all[i]).0)
}

/// Whether what is made of some values is what such a call of them comes to, where the proof
/// covers it: a term for what it covers, and no other term elsewhere than for what it does not.
pub(in crate::kql) open spec fn is_the_word(
    rows: RowsSay,
    word: Wording,
    all: Seq<(Term, Type)>,
    r: Worded,
) -> bool {
    match r {
        Worded::Is(t) => {
            &&& plainly(t.formal())
            &&& no_constant(t.formal())
            &&& forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                #![trigger asks(q, w, at), all_worth(w, at, all, vs)]
                q.rows == rows && asks(q, w, at) && all_worth(w, at, all, vs) && fits_word(
                    q,
                    word,
                    vs,
                    types_in(all),
                    constants_in(all),
                ) && are_settled(vs, constants_in(all)) && are_read(all) ==> worth_any(
                    w,
                    t,
                    at,
                    word_value(q, word, vs, types_in(all), constants_in(all)),
                )
        },
        Worded::Without(t, ..) => plainly(t.formal()) && fits_nothing(word, all),
        Worded::Not => fits_nothing(word, all),
    }
}

/// Whether the proof covers no such call of these.
pub(in crate::kql) open spec fn fits_nothing(word: Wording, all: Seq<(Term, Type)>) -> bool {
    are_read(all) ==> forall|q: Asked, vs: Seq<Comes>|
        vs.len() == all.len() ==> !#[trigger] fits_word(
            q,
            word,
            vs,
            types_in(all),
            constants_in(all),
        )
}

// ------------------------------------------------------------------ what the walk promises
/// What the walk of such a call promises: what [`super::frame::walks`] does, of the values
/// that it is given.
pub(in crate::kql) open spec fn walks_word(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    word: Wording,
    of: Seq<Expr>,
    r: Expressed,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> covered(q, #[trigger] of[i])) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) && fits_word(
                q,
                word,
                values_said(q, of),
                types_said(q, of),
                constants_said(q, of),
            ) ==> (r matches Expressed::Value(t, ty) && ty == word_type(word) && no_constant(
                t.formal(),
            ) && worth_any(
                w,
                t,
                at,
                word_value(q, word, values_said(q, of), types_said(q, of), constants_said(q, of)),
            ))
        }
}

/// What `extract(…, typeof(T))` makes of its first three values.
pub(in crate::kql) open spec fn typed_word(to: Type) -> Wording {
    if to == Type::Dyn {
        Wording::Held
    } else {
        Wording::Extract
    }
}

/// What it comes to.
pub(in crate::kql) open spec fn typed_value(
    q: Asked,
    to: Type,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Comes {
    let found = word_value(q, typed_word(to), args, types, consts);
    if to == Type::Dyn {
        found
    } else {
        converted(q, found, Type::Str, to)
    }
}

/// What the walk of it promises: of the group, and of the term that is the group made a `T`.
pub(in crate::kql) open spec fn walks_typed(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    to: Type,
    inner: Expressed,
    term: Term,
) -> bool {
    &&& walks_word(before, row0, after, row1, typed_word(to), of, inner)
    &&& inner matches Expressed::Value(t, _) ==> if to == Type::Dyn {
        term == t
    } else {
        &&& no_constant(t.formal()) ==> no_constant(term.formal())
        &&& is_converted(before.s.follows().says().rows, t, Type::Str, to, term)
    }
}

// ------------------------------------------------------------------ what KQL means by them
/// What the functions here are called has no other meaning.
proof fn lemma_apart(name: Text, n: nat)
    requires
        word_named(name, n) is Some,
    ensures
        meaning::calls::conversion_target(name) is None,
        !meaning::calls::is_parse_json(name),
        !meaning::calls::is_window(name),
        !super::told_calls::is_a_row(name),
        choice_named(name, n) is None,
        word_named(name, n) != Some(Wording::ExtractAll) ==> name != "extract_all"@ && name
            != "extractall"@,
        word_named(name, n) != Some(Wording::Slice) ==> name != "array_slice"@,
        name != "abs"@ && name != "round"@ && name != "bag_pack"@ && name != "pack"@ && name
            != "pack_dictionary"@ && name != "pack_array"@ && name != "range"@,
        name != "isnull"@ && name != "isnotnull"@ && name != "notnull"@ && name != "isempty"@
            && name != "isnotempty"@ && name != "notempty"@ && name != "not"@ && name != "iff"@
            && name != "iif"@ && name != "case"@ && name != "coalesce"@ && name != "now"@ && name
            != "ago"@ && name != "ingestion_time"@ && name != "bin"@ && name != "floor"@ && name
            != "column_ifexists"@ && name != "columnifexists"@ && name != "toscalar"@ && name
            != "materialize"@,
{
    letters!["tostring" "toint" "tolong" "toreal" "todouble" "todecimal" "tobool" "toboolean"
        "todatetime" "totimespan" "totime" "toguid" "parse_json" "todynamic" "parsejson" "prev"
        "next" "row_number" "row_cumsum" "abs" "round" "extract_all" "extractall" "bag_pack"
        "pack" "pack_dictionary" "pack_array" "range" "array_slice" "isnull" "isnotnull"
        "notnull" "isempty" "isnotempty" "notempty" "not" "iff" "iif" "case" "coalesce" "now"
        "ago" "ingestion_time" "bin" "floor" "column_ifexists" "columnifexists" "toscalar"
        "materialize" "strcat_delim" "strcat" "split" "substring" "replace_string"
        "replace_regex" "replace" "trim" "trim_start" "trim_end" "extract" "extract_json"
        "extractjson"];
    assert(calls::is_named(calls::Known::Strcat, "strcat"@));
    assert(calls::is_named(calls::Known::StrcatDelim, "strcat_delim"@));
    assert(calls::is_named(calls::Known::Split, "split"@));
    assert(calls::is_named(calls::Known::Substring, "substring"@));
    assert(calls::is_named(calls::Known::ReplaceString, "replace_string"@));
    assert(calls::is_named(calls::Known::ReplaceRegex, "replace_regex"@));
    assert(calls::is_named(calls::Known::Replace, "replace"@));
    assert(calls::is_named(calls::Known::Trim(true, true), "trim"@));
    assert(calls::is_named(calls::Known::Trim(true, false), "trim_start"@));
    assert(calls::is_named(calls::Known::Trim(false, true), "trim_end"@));
    assert(calls::is_named(calls::Known::Extract, "extract"@));
    assert(calls::is_named(calls::Known::ExtractAll, "extract_all"@));
    assert(calls::is_named(calls::Known::ExtractAll, "extractall"@));
    assert(calls::is_named(calls::Known::ExtractJson, "extract_json"@));
    assert(calls::is_named(calls::Known::ExtractJson, "extractjson"@));
    assert(calls::is_named(calls::Known::ArraySlice, "array_slice"@));
}

/// The one name of a slice.
pub(in crate::kql) proof fn lemma_slice_named(name: Text, n: nat)
    ensures
        word_named(name, n) == Some(Wording::Slice) ==> name == "array_slice"@,
{
}

/// The names here are each their own.
proof fn lemma_names()
    ensures
        "strcat_delim"@ != "strcat"@ && "strcat_delim"@ != "split"@ && "strcat_delim"@
            != "substring"@ && "strcat_delim"@ != "replace_string"@ && "strcat_delim"@
            != "replace_regex"@ && "strcat_delim"@ != "replace"@ && "strcat_delim"@ != "trim"@
            && "strcat_delim"@ != "trim_start"@ && "strcat_delim"@ != "trim_end"@ && "strcat_delim"@
            != "extract"@,
        "strcat"@ != "split"@ && "strcat"@ != "substring"@ && "strcat"@ != "replace_string"@
            && "strcat"@ != "replace_regex"@ && "strcat"@ != "replace"@ && "strcat"@ != "trim"@
            && "strcat"@ != "trim_start"@ && "strcat"@ != "trim_end"@ && "strcat"@ != "extract"@,
        "split"@ != "substring"@ && "split"@ != "trim"@ && "split"@ != "trim_start"@ && "split"@
            != "trim_end"@,
        "replace_string"@ != "substring"@ && "replace_string"@ != "replace_regex"@
            && "replace_string"@ != "replace"@ && "replace_string"@ != "extract"@,
        "replace_regex"@ != "substring"@ && "replace_regex"@ != "replace"@ && "replace_regex"@
            != "extract"@,
        "replace"@ != "substring"@ && "replace"@ != "extract"@,
        "extract"@ != "substring"@,
        "trim"@ != "substring"@ && "trim"@ != "trim_start"@ && "trim"@ != "trim_end"@,
        "trim_start"@ != "substring"@ && "trim_start"@ != "trim_end"@ && "trim_end"@
            != "substring"@,
        "trim_start"@ != "extract"@ && "trim_end"@ != "extract"@ && "trim"@ != "extract"@,
        "extract_all"@ != "extract"@ && "extract_all"@ != "substring"@ && "extract_all"@
            != "split"@,
        "extractall"@ != "extract"@ && "extractall"@ != "substring"@ && "extractall"@ != "split"@,
        "extract_all"@ != "replace"@ && "extract_all"@ != "replace_regex"@ && "extract_all"@
            != "replace_string"@ && "extract_all"@ != "trim"@,
        "extractall"@ != "replace"@ && "extractall"@ != "replace_regex"@ && "extractall"@
            != "replace_string"@ && "extractall"@ != "trim"@,
{
    letters!["strcat" "strcat_delim" "split" "substring" "replace_string" "replace_regex" "replace"
        "trim" "trim_start" "trim_end" "extract" "extract_all" "extractall"];
}

/// A call that is worded is no other that the proof covers.
pub(in crate::kql) proof fn lemma_worded_apart(name: Text, n: nat)
    ensures
        word_named(name, n) is Some ==> choice_named(name, n) is None
            && meaning::calls::conversion_target(name) is None && !super::told_calls::is_a_row(name)
            && !meaning::calls::is_parse_json(name),
{
    if word_named(name, n) is Some {
        lemma_apart(name, n);
    }
}

/// What is worded is a name with so many values.
pub(in crate::kql) proof fn lemma_is_worded(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
)
    ensures
        is_worded(q, name, args, types, consts) == (word_named(name, args.len()) matches Some(word)
            && fits_word(q, word, args, types, consts)),
{
}

/// The type of such a call.
proof fn lemma_word_type(
    q: Asked,
    name: Text,
    word: Wording,
    types: Seq<Type>,
    first: Option<Value>,
    typed: Option<Type>,
)
    requires
        word_named(name, types.len()) == Some(word),
        word is Extract || word is ExtractJson ==> typed is None,
    ensures
        builtin_type(q.rows, name, types, first, typed, q.columns) == word_type(word),
{
    lemma_apart(name, types.len());
    lemma_names();
}

/// Whether these are the values of a call that the proof covers.
spec fn is_said_so(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
) -> bool {
    &&& word_named(name, args.len()) == Some(word)
    &&& fits_word(q, word, args, types, consts)
    &&& are_settled(args, consts)
    &&& types.len() == args.len()
    &&& consts.len() == args.len()
    &&& word is Extract || word is ExtractJson ==> typed is None
}

/// Whether what is worded is what KQL means.
spec fn means_word(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
) -> bool {
    forall|f: Fate<Value>| #[trigger]
        word_value(q, word, args, types, consts)(f) ==> builtin(
            q,
            name,
            args,
            types,
            consts,
            written,
            typed,
        )(f)
}

/// The texts of the values are those that the meaning reads.
proof fn lemma_said(q: Asked, args: Seq<Comes>, types: Seq<Type>, consts: Seq<Option<Value>>)
    ensures
        as_texts(q, args, types, consts) =~= texts_said(q, args, types, consts),
{
}

/// What KQL means by `strcat` and `replace_string`.
proof fn lemma_joined_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is Strcat || word is Delimited || word is ReplaceString,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
}

/// By `split`.
proof fn lemma_split_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is Split || word is Part,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
    assert(args[1] == just(consts[1]->0));
    assert(texts_said(q, args, types, consts)[1] == args[1]);
}

/// By `substring`.
proof fn lemma_substring_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is Substring,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
    lemma_cut_means(q, texts_said(q, args, types, consts)[0], args, types, consts);
}

/// By `replace_regex` and `replace`.
proof fn lemma_rewrite_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is ReplaceRegex || word is Replace,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
}

/// By `trim` and its like.
proof fn lemma_trim_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is Trim,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
}

/// By `extract`.
proof fn lemma_extract_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is Extract,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
}

/// By `extract_all`.
proof fn lemma_all_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is ExtractAll,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
}

/// By `extract_json`.
proof fn lemma_path_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is ExtractJson,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
}

/// By `array_slice`.
proof fn lemma_slice_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        is_said_so(q, name, word, args, types, consts, written, typed),
        word is Slice,
        written[0] ==> consts[0] is Some,
    ensures
        means_word(q, name, word, args, types, consts, written, typed),
{
    lemma_apart(name, args.len());
    lemma_names();
    lemma_said(q, args, types, consts);
}

/// What KQL means by such a call.
pub(in crate::kql) proof fn lemma_word_means(
    q: Asked,
    name: Text,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        word_named(name, args.len()) == Some(word),
        fits_word(q, word, args, types, consts),
        are_settled(args, consts),
        types.len() == args.len(),
        consts.len() == args.len(),
        word is Extract || word is ExtractJson ==> typed is None,
        word is Slice ==> (written[0] ==> consts[0] is Some),
    ensures
        !meaning::calls::is_parse_json(name),
        !meaning::calls::is_window(name),
        builtin_type(q.rows, name, types, consts[0], typed, q.columns) == word_type(word),
        forall|f: Fate<Value>| #[trigger]
            word_value(q, word, args, types, consts)(f) ==> builtin(
                q,
                name,
                args,
                types,
                consts,
                written,
                typed,
            )(f),
{
    lemma_apart(name, args.len());
    lemma_word_type(q, name, word, types, consts[0], typed);
    match word {
        Wording::Strcat | Wording::Delimited | Wording::ReplaceString => lemma_joined_means(
            q,
            name,
            word,
            args,
            types,
            consts,
            written,
            typed,
        ),
        Wording::Split | Wording::Part => lemma_split_means(
            q,
            name,
            word,
            args,
            types,
            consts,
            written,
            typed,
        ),
        Wording::Substring => lemma_substring_means(
            q,
            name,
            word,
            args,
            types,
            consts,
            written,
            typed,
        ),
        Wording::ReplaceRegex | Wording::Replace => lemma_rewrite_means(
            q,
            name,
            word,
            args,
            types,
            consts,
            written,
            typed,
        ),
        Wording::Trim(..) => lemma_trim_means(q, name, word, args, types, consts, written, typed),
        Wording::Extract => lemma_extract_means(q, name, word, args, types, consts, written, typed),
        // No name alone asks for it.
        Wording::Held => {},
        Wording::ExtractAll => lemma_all_means(q, name, word, args, types, consts, written, typed),
        Wording::ExtractJson => lemma_path_means(
            q,
            name,
            word,
            args,
            types,
            consts,
            written,
            typed,
        ),
        Wording::Slice => lemma_slice_means(q, name, word, args, types, consts, written, typed),
    }
}

/// A cut from a place that the query writes is `substring`.
proof fn lemma_cut_means(
    q: Asked,
    s: Comes,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
)
    requires
        args.len() == 2 || args.len() == 3,
        types.len() == args.len(),
        are_settled(args, consts),
        the_number(types[1], consts[1]) is Some,
        args.len() == 3 ==> the_number(types[2], consts[2]) is Some,
    ensures
        forall|f: Fate<Value>| #[trigger]
            cut(s, the_number(types[1], consts[1])->0, the_count(types, consts))(f) ==> substring(
                s,
                args,
            )(f),
{
    let n = the_number(types[1], consts[1])->0;
    let count = the_count(types, consts);
    let less = cut(s, n, count);
    let more = substring(s, args);
    assert(args[1] == just(Value::Int(n)));
    lemma_a_number(n);
    if args.len() == 3 {
        assert(args[2] == just(Value::Int(count->0)));
        lemma_a_number(count->0);
    }
    assert forall|f: Fate<Value>| #[trigger] less(f) implies more(f) by {
        let g = choose|g: Fate<Value>| #[trigger]
            s(g) && match g {
                Ok(v) => just(Value::Str(super::meaning::calls::cut_text(text_of(v), n, count)))(f),
                Err(stop) => f == Err::<Value, Stop>(stop),
            };
        assert(s(g));
        assert(args[1](Ok::<Value, Stop>(Value::Int(n))));
        if args.len() == 3 {
            assert(args[2](Ok::<Value, Stop>(Value::Int(count->0))));
        }
    }
}

/// A whole number is a place.
proof fn lemma_a_number(n: int)
    requires
        fits(n),
    ensures
        meaning::calls::placed(Value::Int(n)) == Some(n),
{
    assert(n % 1 == 0 && n / 1 == n);
}

// ------------------------------------------------------------------ what is made of terms
/// Of what is always a text, "" for null changes nothing.
pub(in crate::kql) proof fn lemma_text_stays(may: Comes)
    requires
        gives_text(may),
    ensures
        forall|f: Fate<Value>| #[trigger] mapped_text(may)(f) ==> may(f),
{
}

/// Whether "" may come where null may.
pub(in crate::kql) open spec fn gives_text(may: Comes) -> bool {
    may(Ok(Value::Missing)) ==> may(Ok(Value::Str(Seq::empty())))
}

/// What these calls give is a text.
pub(in crate::kql) proof fn lemma_gives_text(
    q: Asked,
    word: Wording,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
)
    requires
        !(word is Split) && !(word is Part) && !(word is Strcat) && !(word is Delimited) && !(
        word is Extract) && !(word is ExtractAll) && !(word is Held) && !(word is Slice),
    ensures
        gives_text(word_value(q, word, args, types, consts)),
{
    let may = word_value(q, word, args, types, consts);
    let none = Ok::<Value, Stop>(Value::Missing);
    let empty = Ok::<Value, Stop>(Value::Str(Seq::empty()));
    if may(none) {
        let said = texts_said(q, args, types, consts);
        match word {
            Wording::ReplaceString => {
                let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
                    drawn(said, fates) && none == match crate::told::outcomes::in_order(fates) {
                        Ok(values) => Ok::<Value, Stop>(meaning::calls::swapping()(values)),
                        Err(stop) => Err(stop),
                    };
                assert(drawn(said, fates));
            },
            _ => {},
        }
    }
}

/// `concat` of values that are texts is their texts, one after another.
proof fn lemma_all_strings(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> one(#[trigger] values[i]) is Str,
    ensures
        all_texts(values.map_values(|v: Value| one(v))) == Some(
            values.map_values(|v: Value| text_of(v)),
        ),
    decreases values.len(),
{
    let ones = values.map_values(|v: Value| one(v));
    let said = values.map_values(|v: Value| text_of(v));
    if values.len() > 0 {
        let rest = values.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies one(#[trigger] rest[i]) is Str by {
            assert(rest[i] == values[i]);
        }
        lemma_all_strings(rest);
        assert(ones.drop_last() =~= rest.map_values(|v: Value| one(v)));
        assert(ones.last() == one(values.last()));
        assert(rest.map_values(|v: Value| text_of(v)).push(text_of(values.last())) =~= said);
    } else {
        assert(said =~= Seq::<Text>::empty());
    }
}

/// What `concat` gives of texts.
proof fn lemma_concat_value(e: Env, values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> one(#[trigger] values[i]) is Str,
    ensures
        called(e, concat(), false)(values) == Ok::<Value, Stop>(joining()(values)),
{
    let ones = values.map_values(|v: Value| one(v));
    assert forall|i: int| 0 <= i < ones.len() implies (#[trigger] ones[i]) is Str by {
        assert(ones[i] == one(values[i]));
    }
    lemma_all_strings(values);
    reveal(call);
    reveal(function);
}

/// `concat`, as a call without options is read.
pub(in crate::kql) open spec fn concat() -> means::Function {
    means::Function::Concat { missing: means::Choice::Set("spread"@) }
}

/// `concat` of terms is `strcat` of what they come to.
pub(in crate::kql) proof fn lemma_concat(
    w: World,
    r: Term,
    args: Seq<Term>,
    at: Scope,
    may: Seq<Comes>,
)
    requires
        made_call(r, concat(), args),
        args.len() == may.len(),
        forall|i: int|
            0 <= i < args.len() ==> worth_any(w, #[trigger] args[i], at, may[i]) && texts(may[i]),
    ensures
        worth_any(w, r, at, joined_all(may)),
{
    let f = concat();
    assert forall|fates: Seq<Fate<Value>>, values: Seq<Value>| #[trigger]
        drawn(may, fates) && each(fates.len(), |i: int| fates[i]) == Ok::<Seq<Value>, Stop>(
            values,
        ) implies #[trigger] called(w.env, f, false)(values) == Ok::<Value, Stop>(
        joining()(values),
    ) by {
        lemma_each(fates.len(), |i: int| fates[i]);
        assert forall|i: int| 0 <= i < values.len() implies one(#[trigger] values[i]) is Str by {
            assert(may[i](fates[i]));
            assert(worth_any(w, args[i], at, may[i]));
            assert((|i: int| fates[i])(i) == Ok::<Value, Stop>(values[i]));
        }
        lemma_concat_value(w.env, values);
    }
    lemma_comes_all(w, r, f, args, at, may, joining());
}

// ------------------------------------------------------------------ what is covered is met
/// A call of these names is covered where its values fit.
proof fn lemma_is_covered(q: Asked, e: Expr, name: Text, of: Seq<Expr>)
    requires
        q.group is None,
        is_call(e, name, of),
        0 < of.len() <= 3,
        of.len() == 3 ==> !(of[2].says is Call),
        forall|i: int| 0 <= i < of.len() ==> covered(q, #[trigger] of[i]),
        is_worded(q, name, values_said(q, of), types_said(q, of), constants_said(q, of)),
        name == "array_slice"@ ==> !meaning::written_here(q, of[0]),
    ensures
        covered(q, e),
{
    if let Says::Call(c) = e.says {
        assert(values_of(c.args@) =~= of);
        assert(c.args@[0] == Argument::Of(of[0]));
        assert(settles_its_list(q, c));
        assert forall|i: int| 0 <= i < c.args@.len() implies (
        #[trigger] c.args@[i] matches Argument::Of(a) && covered(q, a)) by {
            assert(covered(q, of[i]));
        }
        assert(typed_by(c.args@) is None);
    }
}

/// `array_slice(d, 0, 1)` of a `dynamic` that holds one list.
proof fn check_slice(q: Asked, e: Expr, d: Expr, from: Expr, to: Expr)
    requires
        q.group is None,
        is_column(q, d, Type::Dyn),
        one_list(meaning::value(q, d)),
        is_literal(from, Constant::Int(0), Type::Long),
        is_literal(to, Constant::Int(1), Type::Long),
        is_call(e, "array_slice"@, seq![d, from, to]),
    ensures
        covered(q, e),
{
    letters!["array_slice" "split" "substring" "extract" "replace" "replace_regex" "strcat"
        "replace_string" "strcat_delim"];
    let of = seq![d, from, to];
    let (args, types, consts) = (values_said(q, of), types_said(q, of), constants_said(q, of));
    assert(types[0] == Type::Dyn && args[0] == meaning::value(q, d));
    assert(types[1] == Type::Long && consts[1] == Some(Value::Int(0)));
    assert(types[2] == Type::Long && consts[2] == Some(Value::Int(1)));
    lemma_is_covered(q, e, "array_slice"@, of);
}

/// `extract_json("$.a", s)` of a `string` that is there.
proof fn check_path(q: Asked, e: Expr, path: Expr, s: Expr, a: Constant)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        texts(meaning::value(q, s)),
        a matches Constant::Text(c) && c@ == seq!['$', '.', 'a'],
        is_literal(path, a, Type::Str),
        is_call(e, "extract_json"@, seq![path, s]),
    ensures
        covered(q, e),
{
    letters!["extract_json" "strcat" "split" "trim" "trim_start" "trim_end" "extract_all"
        "extractall"];
    let of = seq![path, s];
    let (args, types, consts) = (values_said(q, of), types_said(q, of), constants_said(q, of));
    assert(types[1] == Type::Str && consts[1] is None && args[1] == meaning::value(q, s));
    assert(types[0] == Type::Str && consts[0] == value_in(a));
    assert(texts(texts_said(q, args, types, consts)[1]));
    super::json_path::lemma_reads_a_name();
    lemma_is_covered(q, e, "extract_json"@, of);
}

/// `split(s, ",")` of a `string` that is there.
proof fn check_split(q: Asked, e: Expr, s: Expr, by: Expr, comma: Constant)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        texts(meaning::value(q, s)),
        comma matches Constant::Text(c) && c@.len() == 1,
        is_literal(by, comma, Type::Str),
        is_call(e, "split"@, seq![s, by]),
    ensures
        covered(q, e),
{
    letters!["strcat" "split"];
    let of = seq![s, by];
    let (args, types, consts) = (values_said(q, of), types_said(q, of), constants_said(q, of));
    assert(types[0] == Type::Str && consts[0] is None && args[0] == meaning::value(q, s));
    assert(types[1] == Type::Str && consts[1] == value_in(comma));
    assert(texts(texts_said(q, args, types, consts)[0]));
    lemma_is_covered(q, e, "split"@, of);
}

/// `split(s, ",", 0)` of a `string` that is there, and `split(s, ",", -1)`.
proof fn check_part(q: Asked, e: Expr, s: Expr, by: Expr, which: Expr, comma: Constant, n: i64)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        texts(meaning::value(q, s)),
        is_single(meaning::value(q, s)),
        comma matches Constant::Text(c) && c@.len() == 1,
        is_literal(by, comma, Type::Str),
        is_literal(which, Constant::Int(n), Type::Long),
        n >= -1,
        is_call(e, "split"@, seq![s, by, which]),
    ensures
        covered(q, e),
{
    lemma_names();
    let of = seq![s, by, which];
    let (args, types, consts) = (values_said(q, of), types_said(q, of), constants_said(q, of));
    assert(types[0] == Type::Str && consts[0] is None && args[0] == meaning::value(q, s));
    assert(types[1] == Type::Str && consts[1] == value_in(comma));
    assert(types[2] == Type::Long && consts[2] == Some(Value::Int(n as int)));
    let said = texts_said(q, args, types, consts)[0];
    assert(said =~= args[0]);
    lemma_is_covered(q, e, "split"@, of);
}

/// `strcat_delim("-", s, s)`.
proof fn check_delimited(q: Asked, e: Expr, s: Expr, dash: Expr, text: Constant)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        texts(meaning::value(q, s)),
        text is Text,
        is_literal(dash, text, Type::Str),
        is_call(e, "strcat_delim"@, seq![dash, s, s]),
    ensures
        covered(q, e),
{
    lemma_names();
    let of = seq![dash, s, s];
    let (args, types, consts) = (values_said(q, of), types_said(q, of), constants_said(q, of));
    let said = texts_said(q, args, types, consts);
    assert(types[0] == Type::Str && consts[0] == value_in(text));
    assert forall|i: int| 1 <= i < args.len() implies texts(#[trigger] said[i]) by {
        assert(args[i] == meaning::value(q, s) && types[i] == Type::Str);
        assert(consts[i] is None);
    }
    lemma_is_covered(q, e, "strcat_delim"@, of);
}

/// `strcat(s, "-", s)`.
proof fn check_strcat(q: Asked, e: Expr, s: Expr, dash: Expr, text: Constant)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        texts(meaning::value(q, s)),
        text is Text,
        is_literal(dash, text, Type::Str),
        is_call(e, "strcat"@, seq![s, dash, s]),
    ensures
        covered(q, e),
{
    check_strcat_texts(q, s, dash, text);
    lemma_is_covered(q, e, "strcat"@, seq![s, dash, s]);
}

/// Each of its arguments is said to be a text.
proof fn check_strcat_texts(q: Asked, s: Expr, dash: Expr, text: Constant)
    requires
        is_column(q, s, Type::Str),
        texts(meaning::value(q, s)),
        text is Text,
        is_literal(dash, text, Type::Str),
    ensures
        ({
            let of = seq![s, dash, s];
            let said = texts_said(q, values_said(q, of), types_said(q, of), constants_said(q, of));
            forall|i: int| 0 <= i < of.len() ==> texts(#[trigger] said[i])
        }),
{
    let of = seq![s, dash, s];
    let (args, types, consts) = (values_said(q, of), types_said(q, of), constants_said(q, of));
    let said = texts_said(q, args, types, consts);
    assert(meaning::value(q, dash) == just(value_in(text)->0));
    assert forall|i: int| 0 <= i < of.len() implies texts(#[trigger] said[i]) by {
        assert(args[i] == meaning::value(q, of[i]) && types[i] == Type::Str);
        assert(consts[i] == constant(q, of[i]));
    }
}

/// `substring(s, 0, 3)` of a text that is not too long.
proof fn check_substring(q: Asked, e: Expr, s: Expr, zero: Expr, three: Expr)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        short(meaning::value(q, s)),
        is_literal(zero, Constant::Int(0), Type::Long),
        is_literal(three, Constant::Int(3), Type::Long),
        is_call(e, "substring"@, seq![s, zero, three]),
    ensures
        covered(q, e),
{
    lemma_names();
    let of = seq![s, zero, three];
    let (args, types, consts) = (values_said(q, of), types_said(q, of), constants_said(q, of));
    assert(types[0] == Type::Str && consts[0] is None && args[0] == meaning::value(q, s));
    assert(types[1] == Type::Long && consts[1] == Some(Value::Int(0)));
    assert(types[2] == Type::Long && consts[2] == Some(Value::Int(3)));
    assert(short(texts_said(q, args, types, consts)[0]));
    lemma_is_covered(q, e, "substring"@, of);
}

/// A value that no constant is, at a whole number that the query writes, is covered.
proof fn lemma_element_covered(q: Asked, e: Expr, of: Expr, which: Expr, n: i64)
    requires
        covered(q, of),
        meaning::type_of(q, of) == Type::Dyn,
        constant(q, of) is None,
        !meaning::written_here(q, of),
        is_literal(which, Constant::Int(n), Type::Long),
        e.says matches Says::Index(a, b) && *a == of && *b == which,
    ensures
        covered(q, e),
{
    assert(covered(q, which));
    assert(constant(q, which) == Some(Value::Int(n as int)));
    assert(meaning::type_of(q, which) == Type::Long);
}

/// `d[0]` of a `dynamic` column.
proof fn check_an_element(q: Asked, e: Expr, d: Expr, which: Expr, n: i64)
    requires
        q.group is None,
        is_column(q, d, Type::Dyn),
        is_literal(which, Constant::Int(n), Type::Long),
        e.says matches Says::Index(a, b) && *a == d && *b == which,
    ensures
        covered(q, e),
{
    assert(covered(q, d));
    assert(meaning::type_of(q, d) == Type::Dyn);
    assert(constant(q, d) is None);
    assert(!meaning::written_here(q, d));
    lemma_element_covered(q, e, d, which, n);
}

/// `split(s, ",")[0]` of a `string` that is there.
proof fn check_an_element_of_a_split(
    q: Asked,
    e: Expr,
    parts: Expr,
    s: Expr,
    by: Expr,
    which: Expr,
    comma: Constant,
    n: i64,
)
    requires
        q.group is None,
        is_column(q, s, Type::Str),
        texts(meaning::value(q, s)),
        comma matches Constant::Text(c) && c@.len() == 1,
        is_literal(by, comma, Type::Str),
        is_literal(which, Constant::Int(n), Type::Long),
        is_call(parts, "split"@, seq![s, by]),
        e.says matches Says::Index(a, b) && *a == parts && *b == which,
    ensures
        covered(q, e),
{
    check_split(q, parts, s, by, comma);
    lemma_split_type(q, parts, s, by);
    lemma_element_covered(q, e, parts, which, n);
}

/// What `split` gives is no constant, and is loose.
proof fn lemma_split_type(q: Asked, parts: Expr, s: Expr, by: Expr)
    requires
        q.group is None,
        is_call(parts, "split"@, seq![s, by]),
    ensures
        meaning::type_of(q, parts) == Type::Dyn,
        constant(q, parts) is None,
        !meaning::written_here(q, parts),
{
    if let Says::Call(c) = parts.says {
        lemma_names();
        assert(meaning::argument_types(q, parts).len() == 2);
        assert(typed_by(c.args@) is None);
        super::frame::lemma_builtin_type(q, parts, c);
        lemma_word_type(
            q,
            "split"@,
            Wording::Split,
            meaning::argument_types(q, parts),
            meaning::constant_argument(q, c, 0),
            None,
        );
    }
}

/// `parse_json(s)` of a `string`, and `parse_json(d)` of a `dynamic` column.
proof fn check_json_is_read(q: Asked, e: Expr, of: Expr, ty: Type)
    requires
        q.group is None,
        ty == Type::Str || ty == Type::Dyn,
        is_column(q, of, ty),
        is_call(e, "parse_json"@, seq![of]),
    ensures
        covered(q, e),
{
    assert(covered(q, of));
    assert(meaning::type_of(q, of) == ty);
    assert(constant(q, of) is None);
    if let Says::Call(c) = e.says {
        assert(c.args@[0] == Argument::Of(seq![of][0]));
        assert(super::reparsed::is_reading(q, c));
    }
}

} // verus!
