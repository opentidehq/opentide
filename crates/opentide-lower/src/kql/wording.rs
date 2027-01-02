//! The walk of the calls that make a text of texts or take one apart, whose arguments are values
//! alone: `strcat`, `strcat_delim`, `split`, `substring`, `replace_string`, `replace_regex`, `trim` and
//! `extract`. The other calls are walked in `calling`.
//!
//! Verus: pending #5243
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::arithmetic::{all_worth, constants_in, types_in};
#[cfg(verus_keep_ghost)]
use super::chosen_values::{types_said, values_said};
#[cfg(verus_keep_ghost)]
use super::compared::lemma_const_str;
use super::convert::{self, converted, text_of, whole_of};
#[cfg(verus_keep_ghost)]
use super::frame::{
    asked, covered, is_converted, is_part, lemma_ready_at, lemma_settled_value, means_term,
    reads_alike, ready, values_of, walks_terms,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{
    all_values, delimiting, extracted, extracted_all, extracted_dynamic, grouped, replaced_pattern,
    split_text, swapped_all,
};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{as_written, asks, by_row, converted as value_converted, of_all};
#[cfg(verus_keep_ghost)]
use super::own::{constant_in, constant_int, constant_text, is_counted};
use super::parted;
use super::reparsed;
#[cfg(verus_keep_ghost)]
use super::rows::{lemma_call_is_no_constant, no_constant};
use super::scalar::{Expressed, Row};
#[cfg(verus_keep_ghost)]
use super::texts::reads::{lemma_made_concat, texts as all_texts};
use super::texts::{self, or_empty};
#[cfg(verus_keep_ghost)]
use super::texts::{cut, flagged, is_the_cut, mapped_text};
use super::told_calls;
use super::tree::Argument;
#[cfg(verus_keep_ghost)]
use super::tree::Expr;
use super::types::Type;
#[cfg(verus_keep_ghost)]
use super::worded::{
    are_read, are_settled, constants_said, fits_word, is_the_word, lemma_concat, lemma_gives_text,
    lemma_text_stays, said_text, takes_so_many, texts_said, the_count, the_number, the_text,
    walks_typed, walks_word, word_named, word_type, word_value,
};
use super::{Kql, json_path, leave_unread, list_slice};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{each as each_written, plainly};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_wider_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just, worth_any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};

/// What a call makes of texts.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(super) enum Wording {
    /// `strcat(a, b, …)`.
    Strcat,
    /// `strcat_delim(by, a, b, …)`.
    Delimited,
    /// `split(s, by)`.
    Split,
    /// `split(s, by, n)`.
    Part,
    /// `substring(s, start)` and `substring(s, start, count)`.
    Substring,
    /// `replace_string(s, what, new)`.
    ReplaceString,
    /// `replace_regex(s, what, new)`.
    ReplaceRegex,
    /// `replace(what, new, s)`: the same, the text last.
    Replace,
    /// `trim(what, s)` and its like: whether at the start, and whether at the end.
    Trim(bool, bool),
    /// `extract(pattern, group, s)`.
    Extract,
    /// `extract(pattern, group, s, typeof(dynamic))`, of its first three.
    Held,
    /// `extract_all(pattern, s)`.
    ExtractAll,
    /// `extract_json(path, s)`.
    ExtractJson,
    /// `array_slice(list, from, to)`.
    Slice,
}

/// What is made of a call's values.
#[verus_verify]
pub(super) enum Worded {
    Is(Term),
    /// It does not depend on the argument of this number, whose term is there: why.
    Without(Term, usize, Term, &'static str),
    /// What shapes the answer is not written in the query, or not in a form that is lowered.
    Not,
}

/// What a name makes of so many texts.
#[verus_spec(r =>
    ensures
        r == word_named(name@, count as nat),
        r matches Some(word) ==> takes_so_many(word, count as nat),
)]
pub(super) fn wording_of(name: &str, count: usize) -> Option<Wording> {
    if count >= 1 && name == "strcat" {
        Some(Wording::Strcat)
    } else if count >= 3 && name == "strcat_delim" {
        Some(Wording::Delimited)
    } else if count == 2 && name == "split" {
        Some(Wording::Split)
    } else if count == 3 && name == "split" {
        Some(Wording::Part)
    } else if (count == 2 || count == 3) && name == "substring" {
        Some(Wording::Substring)
    } else if count == 3 && name == "replace_string" {
        Some(Wording::ReplaceString)
    } else if count == 3 && name == "replace_regex" {
        Some(Wording::ReplaceRegex)
    } else if count == 3 && name == "replace" {
        Some(Wording::Replace)
    } else if count == 2 && name == "trim" {
        Some(Wording::Trim(true, true))
    } else if count == 2 && name == "trim_start" {
        Some(Wording::Trim(true, false))
    } else if count == 2 && name == "trim_end" {
        Some(Wording::Trim(false, true))
    } else if count == 3 && name == "extract" {
        Some(Wording::Extract)
    } else if count == 2 && (name == "extract_all" || name == "extractall") {
        Some(Wording::ExtractAll)
    } else if count == 2 && (name == "extract_json" || name == "extractjson") {
        Some(Wording::ExtractJson)
    } else if count == 3 && name == "array_slice" {
        Some(Wording::Slice)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

/// The values of a call of two, and of a third.
spec fn two_and(a: (Term, Type), b: (Term, Type), c: Option<(Term, Type)>) -> Seq<(Term, Type)> {
    match c {
        Some(c) => seq![a, b, c],
        None => seq![a, b],
    }
}

/// Whether a term is a value read as a text.
pub(in crate::kql) open spec fn is_text_of(rows: RowsSay, one: (Term, Type), r: Term) -> bool {
    &&& plainly(r.formal())
    &&& one.1 == Type::Str ==> r == one.0
    &&& forall|q: Asked, w: World, at: Scope, may: Comes|
        #![trigger asks(q, w, at), worth_any(w, one.0, at, may)]
        q.rows == rows && asks(q, w, at) && worth_any(w, one.0, at, may) ==> worth_any(
            w,
            r,
            at,
            said_text(q, may, one.1, constant_in(one.0)),
        )
}

/// Whether some terms are the texts of some values, each.
spec fn are_texts_of(rows: RowsSay, all: Seq<(Term, Type)>, r: Seq<Term>) -> bool {
    r.len() == all.len() && forall|i: int|
        0 <= i < all.len() ==> is_text_of(rows, #[trigger] all[i], r[i])
}

/// They come to what the values do as texts.
proof fn lemma_texts_of(
    q: Asked,
    w: World,
    at: Scope,
    all: Seq<(Term, Type)>,
    r: Seq<Term>,
    vs: Seq<Comes>,
)
    requires
        are_texts_of(q.rows, all, r),
        asks(q, w, at),
        all_worth(w, at, all, vs),
    ensures
        forall|i: int|
            0 <= i < all.len() ==> worth_any(
                w,
                #[trigger] r[i],
                at,
                texts_said(q, vs, types_in(all), constants_in(all))[i],
            ),
{
    assert forall|i: int| 0 <= i < all.len() implies worth_any(
        w,
        #[trigger] r[i],
        at,
        texts_said(q, vs, types_in(all), constants_in(all))[i],
    ) by {
        assert(is_text_of(q.rows, all[i], r[i]));
        assert(worth_any(w, all[i].0, at, vs[i]));
    }
}

/// A text that the query writes is the constant of its term.
pub(in crate::kql) proof fn lemma_written_text(one: (Term, Type), r: Term)
    requires
        one.1 == Type::Str ==> r == one.0,
    ensures
        the_text(one.1, constant_in(one.0)) matches Some(s) ==> constant_text(r) == Some(s),
{
    if let Some(s) = the_text(one.1, constant_in(one.0)) {
        lemma_const_str(one.0, s);
    }
}

/// And a whole number.
pub(in crate::kql) proof fn lemma_written_number(of: Term, n: int)
    requires
        constant_in(of) == Some(Value::Int(n)),
    ensures
        is_counted(of) ==> constant_int(of) == Some(n),
{
}

} // verus!

/// A value as a text.
#[verus_spec(r =>
    requires
        plainly(one.0.formal()),
    ensures
        is_text_of(profile.says().rows, one, r),
)]
fn as_text(profile: &Profile, one: (Term, Type)) -> Term {
    converted(profile, one.0, one.1, Type::Str)
}

/// Values as texts, each.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        are_texts_of(profile.says().rows, all@, r@),
)]
fn as_texts(profile: &Profile, all: Vec<(Term, Type)>) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::with_capacity(all.len());
    proof_decl! { let ghost whole = all@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == whole,
            forall|i: int| 0 <= i < whole.len() ==> plainly((#[trigger] whole[i]).0.formal()),
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> is_text_of(profile.says().rows, #[trigger] whole[i], out@[i]),
    ))]
    for one in all {
        proof! { assert(one == whole[iter.index() as int]); }
        out.push(as_text(profile, one));
    }
    out
}

/// `strcat(a, b)`.
#[verus_spec(r =>
    requires
        all@.len() >= 1,
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Strcat, all@, r),
)]
fn strung(profile: &Profile, all: Vec<(Term, Type)>) -> Worded {
    proof_decl! { let ghost whole = all@; }
    let parts = as_texts(profile, all);
    proof_decl! { let ghost args = parts@; }
    let r = Term::call("concat", parts);
    proof! {
        lemma_made_concat(r, args);
        lemma_call_is_no_constant(r, "concat"@, each_written(args));
        assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
            #![trigger asks(q, w, at), all_worth(w, at, whole, vs)]
            q.rows == profile.says().rows && asks(q, w, at) && all_worth(w, at, whole, vs)
                && fits_word(q, Wording::Strcat, vs, types_in(whole), constants_in(whole)) && are_settled(vs, constants_in(whole))
                implies worth_any(w, r, at, word_value(q, Wording::Strcat, vs, types_in(whole), constants_in(whole))) by {
            lemma_texts_of(q, w, at, whole, args, vs);
            lemma_concat(w, r, args, at, texts_said(q, vs, types_in(whole), constants_in(whole)));
        }
    }
    Worded::Is(r)
}

/// `strcat_delim(by, a, b)`.
#[verus_spec(r =>
    requires
        all@.len() >= 3,
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Delimited, all@, r),
)]
fn strung_with(profile: &Profile, all: Vec<(Term, Type)>) -> Worded {
    proof_decl! { let ghost (whole, word) = (all@, Wording::Delimited); }
    let mut parts = as_texts(profile, all);
    proof_decl! { let ghost args = parts@; }
    let between = parts.remove(0);
    proof_decl! { let ghost rest = parts@; }
    let r = parted::delimited(&between, parts);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
            #![trigger asks(q, w, at), all_worth(w, at, whole, vs)]
            q.rows == profile.says().rows && asks(q, w, at) && all_worth(w, at, whole, vs)
                && fits_word(q, word, vs, types_in(whole), constants_in(whole)) && are_settled(vs, constants_in(whole))
                implies worth_any(w, r, at, word_value(q, word, vs, types_in(whole), constants_in(whole))) by {
            let (types, consts) = (types_in(whole), constants_in(whole));
            let may = texts_said(q, vs, types, consts);
            lemma_texts_of(q, w, at, whole, args, vs);
            let by = the_text(types[0], consts[0])->0;
            assert(vs[0] == just(consts[0]->0));
            assert(may[0] == just(Value::Str(by)));
            assert(worth_any(w, args[0], at, may[0]));
            assert forall|i: int| 0 <= i < rest.len() implies worth_any(w, #[trigger] rest[i], at, may[i + 1]) && all_texts(may[i + 1]) by {
                assert(rest[i] == args[i + 1]);
            }
            assert(worth_any(w, r, at, of_all(may, delimiting())));
        }
    }
    Worded::Is(r)
}

/// The last two of some values, or three.
#[verus_spec(r =>
    ensures
        all@.len() == 2 ==> (r matches Some((a, b, c)) && c is None && all@ =~= seq![a, b]),
        all@.len() == 3 ==> (r matches Some((a, b, c)) && (c matches Some(c) && all@ =~= seq![a, b, c])),
)]
fn two_or_three(mut all: Vec<(Term, Type)>) -> Option<Values> {
    let third = if all.len() == 3 { all.pop() } else { None };
    let second = all.pop()?;
    let first = all.pop()?;
    Some((first, second, third))
}

/// The values of a call of two or three.
type Values = ((Term, Type), (Term, Type), Option<(Term, Type)>);

/// `split(of, by)`.
#[verus_spec(r =>
    requires
        plainly(of.0.formal()),
        plainly(by.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Split, seq![of, by], r),
)]
fn parted(profile: &Profile, of: (Term, Type), by: (Term, Type)) -> Worded {
    proof_decl! { let ghost (whole, word) = (seq![of, by], Wording::Split); }
    let text = as_text(profile, of);
    let sep = as_text(profile, by);
    proof_decl! { let ghost made = seq![text, sep]; }
    proof! { lemma_written_text(by, sep); lemma_two_said(profile.says().rows, whole, made); }
    match texts::split(text, sep) {
        Some(x) => {
            proof! {
                assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                    #![trigger asks(q, w, at), all_worth(w, at, whole, vs)]
                    q.rows == profile.says().rows && asks(q, w, at) && all_worth(w, at, whole, vs)
                        && fits_word(q, word, vs, types_in(whole), constants_in(whole)) && are_settled(vs, constants_in(whole))
                        implies worth_any(w, x, at, word_value(q, word, vs, types_in(whole), constants_in(whole))) by {
                    lemma_texts_of(q, w, at, whole, made, vs);
                    assert(whole[1] == by && types_in(whole)[1] == by.1 && constants_in(whole)[1] == constant_in(by.0));
                    assert(worth_any(w, whole[1].0, at, vs[1]));
                    assert(worth_any(w, made[0], at, texts_said(q, vs, types_in(whole), constants_in(whole))[0]));
                }
            }
            Worded::Is(x)
        }
        None => Worded::Not,
    }
}

/// `split(of, by, which)`.
#[verus_spec(r =>
    requires
        plainly(of.0.formal()),
        plainly(by.0.formal()),
        plainly(which.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Part, seq![of, by, which], r),
)]
fn one_part(profile: &Profile, of: (Term, Type), by: (Term, Type), which: (Term, Type)) -> Worded {
    proof_decl! { let ghost (whole, word) = (seq![of, by, which], Wording::Part); }
    let text = as_text(profile, of);
    let sep = as_text(profile, by);
    proof_decl! { let ghost made = text; }
    proof! {
        lemma_written_text(by, sep);
        if let Some(n) = the_number(which.1, constant_in(which.0)) {
            lemma_written_number(which.0, n);
        }
        assert(whole[0] == of && whole[1] == by && whole[2] == which);
    }
    let number = converted(profile, which.0, which.1, Type::Long);
    let Some(parts) = texts::split(text, sep) else {
        return Worded::Not;
    };
    let Some(x) = parted::split_part(parts, number) else {
        return Worded::Not;
    };
    proof! {
        assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
            #![trigger asks(q, w, at), all_worth(w, at, whole, vs)]
            q.rows == profile.says().rows && asks(q, w, at) && all_worth(w, at, whole, vs)
                && fits_word(q, word, vs, types_in(whole), constants_in(whole)) && are_settled(vs, constants_in(whole)) && are_read(whole)
                implies worth_any(w, x, at, word_value(q, word, vs, types_in(whole), constants_in(whole))) by {
            let (types, consts) = (types_in(whole), constants_in(whole));
            let n = the_number(types[2], consts[2])->0;
            let b = the_text(types[1], consts[1])->0;
            let s = texts_said(q, vs, types, consts)[0];
            let pair = seq![vs[0], vs[1]];
            assert(types[1] == by.1 && consts[1] == constant_in(by.0));
            assert(types[2] == which.1 && consts[2] == constant_in(which.0));
            assert(worth_any(w, whole[0].0, at, vs[0]));
            assert(worth_any(w, whole[1].0, at, vs[1]));
            assert(vs[1] == just(consts[1]->0) && vs[2] == just(consts[2]->0));
            assert(is_text_of(q.rows, of, made));
            assert(worth_any(w, made, at, s));
            assert(worth_any(w, parts, at, split_text(s, just(Value::Str(b)), pair)));
            assert(worth_any(w, x, at, split_text(s, just(Value::Str(b)), vs)));
        }
    }
    Worded::Is(x)
}

/// `substring(of, start, count)`.
#[verus_spec(r =>
    requires
        plainly(of.0.formal()),
        plainly(start.0.formal()),
        count matches Some(c) ==> plainly(c.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Substring, two_and(of, start, count), r),
)]
#[expect(
    clippy::manual_map,
    reason = "the proof does not see through a closure"
)]
fn cut_from(
    profile: &Profile,
    name: &str,
    of: (Term, Type),
    start: (Term, Type),
    count: Option<(Term, Type)>,
) -> Worded {
    proof_decl! {
        let ghost third = count;
        let ghost whole = two_and(of, start, third);
    }
    let text = as_text(profile, of);
    let from = converted(profile, start.0, start.1, Type::Long);
    let many = match count {
        Some((count, ty)) => Some(converted(profile, count, ty, Type::Long)),
        None => None,
    };
    proof_decl! { let ghost many_was = many; }
    proof! {
        if let Some(n) = the_number(start.1, constant_in(start.0)) {
            lemma_written_number(start.0, n);
        }
        if let Some(c) = third {
            if let Some(n) = the_number(c.1, constant_in(c.0)) {
                lemma_written_number(c.0, n);
            }
        }
    }
    match texts::substring(profile, name, text, from, many) {
        Some(x) => {
            let r = or_empty(x);
            proof! {
                lemma_a_cut(profile.says().rows, of, start, third, text, from, many_was, x, r);
            }
            Worded::Is(r)
        }
        None => Worded::Not,
    }
}

/// `replace_string(of, what, new)`.
#[verus_spec(r =>
    requires
        plainly(of.0.formal()),
        plainly(what.0.formal()),
        plainly(new.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::ReplaceString, seq![of, what, new], r),
)]
fn swapped_in(
    profile: &Profile,
    of: (Term, Type),
    what: (Term, Type),
    new: (Term, Type),
) -> Worded {
    proof_decl! { let ghost (whole, word) = (seq![of, what, new], Wording::ReplaceString); }
    let text = as_text(profile, of);
    let old = as_text(profile, what);
    let by = as_text(profile, new);
    proof_decl! { let ghost made = seq![text, old, by]; }
    proof! { lemma_written_text(what, old); lemma_three_said(profile.says().rows, whole, made); }
    match texts::replaces_nothing(&old) {
        None => Worded::Not,
        Some(true) => {
            let because = "it replaces an empty text, which is in none";
            Worded::Without(or_empty(text), 2, by, because)
        }
        Some(false) => {
            let x = texts::replace_string(text, old, by);
            let r = or_empty(x);
            proof! { lemma_a_swap(profile.says().rows, whole, made, x, r); }
            Worded::Is(r)
        }
    }
}

/// `replace_regex(of, what, new)`, and `replace(what, new, of)`.
#[verus_spec(r =>
    requires
        plainly(of.0.formal()),
        plainly(what.0.formal()),
        plainly(new.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::ReplaceRegex, seq![of, what, new], r),
        is_the_word(profile.says().rows, Wording::Replace, seq![what, new, of], r),
)]
fn rewritten(profile: &Profile, of: (Term, Type), what: (Term, Type), new: (Term, Type)) -> Worded {
    let text = as_text(profile, of);
    let pattern = as_text(profile, what);
    let by = as_text(profile, new);
    proof! { lemma_written_text(what, pattern); lemma_written_text(new, by); }
    match texts::replace_regex(text, &pattern, &by) {
        Some(x) => {
            let r = or_empty(x);
            proof! {
                let (p, n) = (constant_text(pattern)->0, constant_text(by)->0);
                let rows = profile.says().rows;
                lemma_a_rewrite(rows, Wording::ReplaceRegex, seq![of, what, new], 0, 1, text, p, n, x, r);
                lemma_a_rewrite(rows, Wording::Replace, seq![what, new, of], 2, 0, text, p, n, x, r);
            }
            Worded::Is(r)
        }
        None => Worded::Not,
    }
}

/// `trim(what, of)` and its like.
#[verus_spec(r =>
    requires
        plainly(what.0.formal()),
        plainly(of.0.formal()),
        start || end,
    ensures
        is_the_word(profile.says().rows, Wording::Trim(start, end), seq![what, of], r),
)]
fn trimmed_of(
    profile: &Profile,
    start: bool,
    end: bool,
    what: (Term, Type),
    of: (Term, Type),
) -> Worded {
    proof_decl! { let ghost (whole, word) = (seq![what, of], Wording::Trim(start, end)); }
    let pattern = as_text(profile, what);
    let text = as_text(profile, of);
    proof! { lemma_written_text(what, pattern); }
    match texts::trim(&pattern, text, start, end) {
        Some(x) => {
            let r = or_empty(x);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                    #![trigger asks(q, w, at), all_worth(w, at, whole, vs)]
                    q.rows == profile.says().rows && asks(q, w, at) && all_worth(w, at, whole, vs)
                        && fits_word(q, word, vs, types_in(whole), constants_in(whole)) && are_settled(vs, constants_in(whole))
                        implies worth_any(w, r, at, word_value(q, word, vs, types_in(whole), constants_in(whole))) by {
                    let (types, consts) = (types_in(whole), constants_in(whole));
                    assert(whole[0] == what && whole[1] == of);
                    assert(worth_any(w, whole[1].0, at, vs[1]));
                    assert(is_text_of(q.rows, of, text));
                    let may = word_value(q, word, vs, types, consts);
                    assert(worth_any(w, x, at, may));
                    lemma_gives_text(q, word, vs, types, consts);
                    lemma_text_stays(may);
                    lemma_wider_worth_any(w, r, at, mapped_text(may), may);
                }
            }
            Worded::Is(r)
        }
        None => Worded::Not,
    }
}

/// `extract(pattern, group, of)`.
#[verus_spec(r =>
    requires
        plainly(what.0.formal()),
        plainly(group.0.formal()),
        plainly(of.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Extract, seq![what, group, of], r),
)]
fn taken_out(
    profile: &Profile,
    what: (Term, Type),
    group: (Term, Type),
    of: (Term, Type),
) -> Worded {
    proof_decl! { let ghost (whole, word) = (seq![what, group, of], Wording::Extract); }
    let pattern = as_text(profile, what);
    let text = as_text(profile, of);
    proof! {
        lemma_written_text(what, pattern);
        if let Some(n) = the_number(group.1, constant_in(group.0)) {
            lemma_written_number(group.0, n);
        }
        assert(whole[0] == what && whole[1] == group && whole[2] == of);
    }
    let Some(written) = text_of(&pattern) else {
        return Worded::Not;
    };
    let Some(number) = whole_of(&group.0) else {
        return Worded::Not;
    };
    if texts::past_groups(written, number) {
        let because = "the pattern has no such group, whatever the text is";
        return Worded::Without(texts::nothing_of(Type::Str), 2, text, because);
    }
    let r = texts::captured(written, number, text);
    proof! { lemma_a_group(profile.says().rows, whole, text, written@, number, r); }
    Worded::Is(r)
}

/// `extract(pattern, group, of, typeof(dynamic))`.
#[verus_spec(r =>
    requires
        plainly(what.0.formal()),
        plainly(group.0.formal()),
        plainly(of.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::Held, seq![what, group, of], r),
)]
fn held_out(
    profile: &Profile,
    what: (Term, Type),
    group: (Term, Type),
    of: (Term, Type),
) -> Worded {
    proof_decl! { let ghost (whole, word) = (seq![what, group, of], Wording::Held); }
    let pattern = as_text(profile, what);
    let text = as_text(profile, of);
    proof! {
        lemma_written_text(what, pattern);
        if let Some(n) = the_number(group.1, constant_in(group.0)) {
            lemma_written_number(group.0, n);
        }
        assert(whole[0] == what && whole[1] == group && whole[2] == of);
    }
    let Some(written) = text_of(&pattern) else {
        return Worded::Not;
    };
    let Some(number) = whole_of(&group.0) else {
        return Worded::Not;
    };
    if texts::past_groups(written, number) {
        let because = "the pattern has no such group, whatever the text is";
        return Worded::Without(texts::nothing_of(Type::Dyn), 2, text, because);
    }
    proof_decl! { let ghost was = text; }
    let r = dynamic_group(profile, written, number, text);
    proof! { lemma_a_held_group(profile.says().rows, whole, was, written@, number, r); }
    Worded::Is(r)
}

/// A group as a `dynamic`: over rows its text, and of a text that the query writes what
/// `parse_json` reads in it.
#[verus_spec(r =>
    requires
        plainly(text.formal()),
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        group >= 0 ==> forall|q: Asked, w: World, at: Scope, s: Comes|
            #![trigger asks(q, w, at), worth_any(w, text, at, s)]
            q.rows == profile.says().rows && asks(q, w, at) && all_texts(s) && worth_any(w, text, at, s)
                ==> worth_any(w, r, at, extracted_dynamic(q, s, pattern@, group as nat)),
)]
pub(super) fn dynamic_group(profile: &Profile, pattern: &str, group: i64, text: Term) -> Term {
    proof_decl! { let ghost was = text; }
    if text.as_constant().is_none() {
        let r = texts::captured_or_none(pattern, group, text);
        proof! {
            if group >= 0 {
                assert forall|q: Asked, w: World, at: Scope, s: Comes|
                    #![trigger asks(q, w, at), worth_any(w, was, at, s)]
                    q.rows == profile.says().rows && asks(q, w, at) && all_texts(s) && worth_any(w, was, at, s)
                        implies worth_any(w, r, at, extracted_dynamic(q, s, pattern@, group as nat)) by {
                    lemma_wider_worth_any(
                        w, r, at, grouped(s, pattern@, group as nat),
                        extracted_dynamic(q, s, pattern@, group as nat),
                    );
                }
            }
        }
        return r;
    }
    let found = texts::captured(pattern, group, text);
    proof_decl! { let ghost made = found; }
    let r = reparsed::read(profile, found);
    proof! {
        if group >= 0 {
            assert forall|q: Asked, w: World, at: Scope, s: Comes|
                #![trigger asks(q, w, at), worth_any(w, was, at, s)]
                q.rows == profile.says().rows && asks(q, w, at) && all_texts(s) && worth_any(w, was, at, s)
                    implies worth_any(w, r, at, extracted_dynamic(q, s, pattern@, group as nat)) by {
                let may = extracted(s, pattern@, group as nat);
                assert(worth_any(w, made, at, may));
                lemma_wider_worth_any(
                    w, r, at, by_row(q, "function"@, "parse_json"@, seq![may]),
                    extracted_dynamic(q, s, pattern@, group as nat),
                );
            }
        }
    }
    r
}

/// `extract_all(pattern, of)`.
#[verus_spec(r =>
    requires
        plainly(what.0.formal()),
        plainly(of.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::ExtractAll, seq![what, of], r),
)]
fn all_taken(profile: &Profile, what: (Term, Type), of: (Term, Type)) -> Worded {
    proof_decl! { let ghost (whole, word) = (seq![what, of], Wording::ExtractAll); }
    let pattern = as_text(profile, what);
    let text = as_text(profile, of);
    proof! {
        lemma_written_text(what, pattern);
        assert(whole[0] == what && whole[1] == of);
    }
    proof_decl! { let ghost (asked, read) = (pattern, text); }
    match texts::extract_all(&pattern, text) {
        Some(x) => {
            proof! { lemma_all_taken(profile.says().rows, whole, asked, read, x); }
            Worded::Is(x)
        }
        None => Worded::Not,
    }
}

/// What a call makes of its values.
#[verus_spec(r =>
    requires
        takes_so_many(word, all@.len()),
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        is_the_word(profile.says().rows, word, all@, r),
)]
fn worded(profile: &Profile, word: Wording, name: &str, all: Vec<(Term, Type)>) -> Worded {
    if let Wording::Strcat = word {
        return strung(profile, all);
    }
    if let Wording::Delimited = word {
        return strung_with(profile, all);
    }
    proof_decl! { let ghost whole = all@; }
    let Some((first, second, third)) = two_or_three(all) else {
        // There are two values or three.
        return Worded::Not;
    };
    proof! {
        assert(whole[0] == first && whole[1] == second);
        if whole.len() == 3 { assert(third == Some(whole[2])); }
    }
    match (word, third) {
        (Wording::Split, None) => parted(profile, first, second),
        (Wording::Part, Some(third)) => one_part(profile, first, second, third),
        (Wording::Trim(start, end), None) => trimmed_of(profile, start, end, first, second),
        (Wording::Substring, third) => cut_from(profile, name, first, second, third),
        (Wording::ReplaceString, Some(third)) => swapped_in(profile, first, second, third),
        (Wording::ReplaceRegex, Some(third)) => rewritten(profile, first, second, third),
        (Wording::Replace, Some(third)) => rewritten(profile, third, first, second),
        (Wording::Extract, Some(third)) => taken_out(profile, first, second, third),
        (Wording::Held, Some(third)) => held_out(profile, first, second, third),
        (Wording::ExtractAll, None) => all_taken(profile, first, second),
        (Wording::ExtractJson, None) => json_path::at_a_path(profile, first, second),
        (Wording::Slice, Some(third)) => list_slice::cut_of(profile, first, second, third),
        _ => Worded::Not,
    }
}

verus! {

/// What `substring` makes is the cut, where the query writes the place.
proof fn lemma_a_cut(
    rows: RowsSay,
    of: (Term, Type),
    start: (Term, Type),
    count: Option<(Term, Type)>,
    text: Term,
    from: Term,
    many: Option<Term>,
    x: Term,
    r: Term,
)
    requires
        is_text_of(rows, of, text),
        the_number(start.1, constant_in(start.0)) is Some ==> from == start.0,
        many is Some == count is Some,
        count matches Some(c) ==> the_number(c.1, constant_in(c.0)) is Some ==> many == Some(c.0),
        is_counted(start.0) && (count matches Some(c) ==> is_counted(c.0)) ==> is_the_cut(
            x,
            text,
            from,
            many,
        ),
        plainly(r.formal()),
        no_constant(r.formal()),
        forall|w: World, at: Scope, may: Comes| #[trigger]
            worth_any(w, x, at, may) ==> worth_any(w, r, at, mapped_text(may)),
    ensures
        is_the_word(rows, Wording::Substring, two_and(of, start, count), Worded::Is(r)),
{
    let word = Wording::Substring;
    let whole = two_and(of, start, count);
    let (types, consts) = (types_in(whole), constants_in(whole));
    assert(whole[0] == of && whole[1] == start);
    assert(types[1] == start.1 && consts[1] == constant_in(start.0));
    if let Some(c) = count {
        assert(whole[2] == c && types[2] == c.1 && consts[2] == constant_in(c.0));
    }
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, at, whole, vs)]
        q.rows == rows && asks(q, w, at) && all_worth(w, at, whole, vs) && fits_word(
            q,
            word,
            vs,
            types,
            consts,
        ) && are_settled(vs, consts) && are_read(whole) implies worth_any(
        w,
        r,
        at,
        word_value(q, word, vs, types, consts),
    ) by {
        let n = the_number(types[1], consts[1])->0;
        assert(worth_any(w, whole[0].0, at, vs[0]));
        assert(worth_any(w, whole[1].0, at, vs[1]));
        assert(vs[1] == just(Value::Int(n)));
        let may = word_value(q, word, vs, types, consts);
        assert(may == cut(texts_said(q, vs, types, consts)[0], n, the_count(types, consts)));
        assert(worth_any(w, text, at, texts_said(q, vs, types, consts)[0]));
        lemma_written_number(start.0, n);
        if let Some(c) = count {
            lemma_written_number(c.0, the_number(types[2], consts[2])->0);
        }
        assert(worth_any(w, x, at, may));
        lemma_gives_text(q, word, vs, types, consts);
        lemma_text_stays(may);
        lemma_wider_worth_any(w, r, at, mapped_text(may), may);
    }
}

/// Whether a term is one text with another for a third, whatever texts they come to.
spec fn is_the_swap(x: Term, made: Seq<Term>) -> bool {
    forall|w: World, at: Scope, s: Comes, o: Comes, n: Comes|
        #![trigger worth_any(w, made[0], at, s), worth_any(w, made[1], at, o), worth_any(w, made[2], at, n)]
        all_texts(s) && all_texts(o) && all_texts(n) && worth_any(w, made[0], at, s) && worth_any(
            w,
            made[1],
            at,
            o,
        ) && worth_any(w, made[2], at, n) ==> worth_any(w, x, at, swapped_all(seq![s, o, n]))
}

/// The same of three texts.
proof fn lemma_one_swap(x: Term, made: Seq<Term>, w: World, at: Scope, said: Seq<Comes>)
    requires
        is_the_swap(x, made),
        said.len() == 3,
        all_texts(said[0]) && all_texts(said[1]) && all_texts(said[2]),
        worth_any(w, made[0], at, said[0]),
        worth_any(w, made[1], at, said[1]),
        worth_any(w, made[2], at, said[2]),
    ensures
        worth_any(w, x, at, swapped_all(said)),
{
    assert(said =~= seq![said[0], said[1], said[2]]);
}

/// What `replace_string` comes to is made of three texts.
proof fn lemma_swaps_texts(
    q: Asked,
    vs: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    said: Seq<Comes>,
)
    requires
        vs.len() == 3,
        fits_word(q, Wording::ReplaceString, vs, types, consts),
        said == texts_said(q, vs, types, consts),
    ensures
        said.len() == 3,
        all_texts(said[0]) && all_texts(said[1]) && all_texts(said[2]),
        word_value(q, Wording::ReplaceString, vs, types, consts) == swapped_all(said),
{
}

/// Three terms are worth the texts of three values.
proof fn lemma_three_worth(
    q: Asked,
    w: World,
    at: Scope,
    all: Seq<(Term, Type)>,
    made: Seq<Term>,
    vs: Seq<Comes>,
    said: Seq<Comes>,
)
    requires
        all.len() == 3,
        are_texts_of(q.rows, all, made),
        asks(q, w, at),
        all_worth(w, at, all, vs),
        said == texts_said(q, vs, types_in(all), constants_in(all)),
    ensures
        worth_any(w, made[0], at, said[0]),
        worth_any(w, made[1], at, said[1]),
        worth_any(w, made[2], at, said[2]),
{
    lemma_texts_of(q, w, at, all, made, vs);
}

/// The same of what three values come to as texts.
proof fn lemma_swapped_worth(
    q: Asked,
    w: World,
    at: Scope,
    all: Seq<(Term, Type)>,
    made: Seq<Term>,
    vs: Seq<Comes>,
    x: Term,
)
    requires
        all.len() == 3,
        are_texts_of(q.rows, all, made),
        is_the_swap(x, made),
        asks(q, w, at),
        all_worth(w, at, all, vs),
        fits_word(q, Wording::ReplaceString, vs, types_in(all), constants_in(all)),
    ensures
        worth_any(
            w,
            x,
            at,
            word_value(q, Wording::ReplaceString, vs, types_in(all), constants_in(all)),
        ),
{
    let said = texts_said(q, vs, types_in(all), constants_in(all));
    lemma_swaps_texts(q, vs, types_in(all), constants_in(all), said);
    lemma_three_worth(q, w, at, all, made, vs, said);
    lemma_one_swap(x, made, w, at, said);
}

/// What `replace_string` makes is the text with the other in it.
proof fn lemma_a_swap(rows: RowsSay, all: Seq<(Term, Type)>, made: Seq<Term>, x: Term, r: Term)
    requires
        all.len() == 3,
        are_texts_of(rows, all, made),
        plainly(r.formal()),
        no_constant(r.formal()),
        is_the_swap(x, made),
        forall|w: World, at: Scope, may: Comes| #[trigger]
            worth_any(w, x, at, may) ==> worth_any(w, r, at, mapped_text(may)),
    ensures
        is_the_word(rows, Wording::ReplaceString, all, Worded::Is(r)),
{
    let word = Wording::ReplaceString;
    let (types, consts) = (types_in(all), constants_in(all));
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, at, all, vs)]
        q.rows == rows && asks(q, w, at) && all_worth(w, at, all, vs) && fits_word(
            q,
            word,
            vs,
            types,
            consts,
        ) && are_settled(vs, consts) && are_read(all) implies worth_any(
        w,
        r,
        at,
        word_value(q, word, vs, types, consts),
    ) by {
        let may = word_value(q, word, vs, types, consts);
        lemma_swapped_worth(q, w, at, all, made, vs, x);
        lemma_gives_text(q, word, vs, types, consts);
        lemma_text_stays(may);
        lemma_wider_worth_any(w, r, at, mapped_text(may), may);
    }
}

/// What `replace_regex` and `replace` make is the text with each match of the pattern rewritten:
/// the text is at `i`, the pattern at `k` and what it is rewritten to after that.
proof fn lemma_a_rewrite(
    rows: RowsSay,
    word: Wording,
    all: Seq<(Term, Type)>,
    i: int,
    k: int,
    text: Term,
    pattern: Text,
    new: Text,
    x: Term,
    r: Term,
)
    requires
        (word is ReplaceRegex && i == 0 && k == 1) || (word is Replace && i == 2 && k == 0),
        all.len() == 3,
        is_text_of(rows, all[i], text),
        plainly(r.formal()),
        no_constant(r.formal()),
        the_text(all[k].1, constant_in(all[k].0)) matches Some(s) ==> s == pattern,
        the_text(all[k + 1].1, constant_in(all[k + 1].0)) matches Some(s) ==> s == new,
        forall|w: World, at: Scope, s: Comes|
            all_texts(s) && #[trigger] worth_any(w, text, at, s) ==> worth_any(
                w,
                x,
                at,
                replaced_pattern(s, pattern, new),
            ),
        forall|w: World, at: Scope, may: Comes| #[trigger]
            worth_any(w, x, at, may) ==> worth_any(w, r, at, mapped_text(may)),
    ensures
        is_the_word(rows, word, all, Worded::Is(r)),
{
    let (types, consts) = (types_in(all), constants_in(all));
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, at, all, vs)]
        q.rows == rows && asks(q, w, at) && all_worth(w, at, all, vs) && fits_word(
            q,
            word,
            vs,
            types,
            consts,
        ) && are_settled(vs, consts) && are_read(all) implies worth_any(
        w,
        r,
        at,
        word_value(q, word, vs, types, consts),
    ) by {
        let may = word_value(q, word, vs, types, consts);
        assert(worth_any(w, all[i].0, at, vs[i]));
        assert(worth_any(w, text, at, said_text(q, vs[i], types[i], consts[i])));
        assert(worth_any(w, x, at, may));
        lemma_gives_text(q, word, vs, types, consts);
        lemma_text_stays(may);
        lemma_wider_worth_any(w, r, at, mapped_text(may), may);
    }
}

/// What `extract_all` makes is the groups.
proof fn lemma_all_taken(rows: RowsSay, all: Seq<(Term, Type)>, pattern: Term, text: Term, r: Term)
    requires
        all.len() == 2,
        is_text_of(rows, all[1], text),
        plainly(r.formal()),
        no_constant(r.formal()),
        the_text(all[0].1, constant_in(all[0].0)) matches Some(s) ==> constant_text(pattern)
            == Some(s),
        constant_text(pattern) matches Some(p) && (!flagged(p) ==> forall|
            w: World,
            at: Scope,
            s: Comes,
        |
            all_texts(s) && #[trigger] worth_any(w, text, at, s) ==> worth_any(
                w,
                r,
                at,
                extracted_all(s, p),
            )),
    ensures
        is_the_word(rows, Wording::ExtractAll, all, Worded::Is(r)),
{
    let word = Wording::ExtractAll;
    let (types, consts) = (types_in(all), constants_in(all));
    assert(types[0] == all[0].1 && consts[0] == constant_in(all[0].0));
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, at, all, vs)]
        q.rows == rows && asks(q, w, at) && all_worth(w, at, all, vs) && fits_word(
            q,
            word,
            vs,
            types,
            consts,
        ) && are_settled(vs, consts) && are_read(all) implies worth_any(
        w,
        r,
        at,
        word_value(q, word, vs, types, consts),
    ) by {
        assert(worth_any(w, all[1].0, at, vs[1]));
        assert(worth_any(w, text, at, texts_said(q, vs, types, consts)[1]));
    }
}

/// What `extract` makes is the group.
proof fn lemma_a_group(
    rows: RowsSay,
    all: Seq<(Term, Type)>,
    text: Term,
    pattern: Text,
    group: i64,
    r: Term,
)
    requires
        all.len() == 3,
        is_text_of(rows, all[2], text),
        plainly(r.formal()),
        no_constant(r.formal()),
        the_text(all[0].1, constant_in(all[0].0)) matches Some(s) ==> s == pattern,
        is_counted(all[1].0) ==> (the_number(all[1].1, constant_in(all[1].0)) matches Some(n) ==> n
            == group),
        group >= 0 ==> forall|w: World, at: Scope, s: Comes|
            all_texts(s) && #[trigger] worth_any(w, text, at, s) ==> worth_any(
                w,
                r,
                at,
                extracted(s, pattern, group as nat),
            ),
    ensures
        is_the_word(rows, Wording::Extract, all, Worded::Is(r)),
{
    let word = Wording::Extract;
    let (types, consts) = (types_in(all), constants_in(all));
    assert(types[0] == all[0].1 && consts[0] == constant_in(all[0].0));
    assert(types[1] == all[1].1 && consts[1] == constant_in(all[1].0));
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, at, all, vs)]
        q.rows == rows && asks(q, w, at) && all_worth(w, at, all, vs) && fits_word(
            q,
            word,
            vs,
            types,
            consts,
        ) && are_settled(vs, consts) && are_read(all) implies worth_any(
        w,
        r,
        at,
        word_value(q, word, vs, types, consts),
    ) by {
        assert(worth_any(w, all[2].0, at, vs[2]));
        assert(worth_any(w, text, at, texts_said(q, vs, types, consts)[2]));
    }
}

/// What `extract` of a `dynamic` makes is that.
proof fn lemma_a_held_group(
    rows: RowsSay,
    all: Seq<(Term, Type)>,
    text: Term,
    pattern: Text,
    group: i64,
    r: Term,
)
    requires
        all.len() == 3,
        is_text_of(rows, all[2], text),
        plainly(r.formal()),
        no_constant(r.formal()),
        the_text(all[0].1, constant_in(all[0].0)) matches Some(s) ==> s == pattern,
        is_counted(all[1].0) ==> (the_number(all[1].1, constant_in(all[1].0)) matches Some(n) ==> n
            == group),
        group >= 0 ==> forall|q: Asked, w: World, at: Scope, s: Comes|
            #![trigger asks(q, w, at), worth_any(w, text, at, s)]
            q.rows == rows && asks(q, w, at) && all_texts(s) && worth_any(w, text, at, s)
                ==> worth_any(w, r, at, extracted_dynamic(q, s, pattern, group as nat)),
    ensures
        is_the_word(rows, Wording::Held, all, Worded::Is(r)),
{
    let word = Wording::Held;
    let (types, consts) = (types_in(all), constants_in(all));
    assert(types[0] == all[0].1 && consts[0] == constant_in(all[0].0));
    assert(types[1] == all[1].1 && consts[1] == constant_in(all[1].0));
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, at, all, vs)]
        q.rows == rows && asks(q, w, at) && all_worth(w, at, all, vs) && fits_word(
            q,
            word,
            vs,
            types,
            consts,
        ) && are_settled(vs, consts) && are_read(all) implies worth_any(
        w,
        r,
        at,
        word_value(q, word, vs, types, consts),
    ) by {
        assert(worth_any(w, all[2].0, at, vs[2]));
        assert(worth_any(w, text, at, texts_said(q, vs, types, consts)[2]));
    }
}

/// Two terms are the texts of two values.
proof fn lemma_two_said(rows: RowsSay, all: Seq<(Term, Type)>, r: Seq<Term>)
    requires
        all.len() == 2 && r.len() == 2,
        is_text_of(rows, all[0], r[0]),
        is_text_of(rows, all[1], r[1]),
    ensures
        are_texts_of(rows, all, r),
{
}

/// And three.
proof fn lemma_three_said(rows: RowsSay, all: Seq<(Term, Type)>, r: Seq<Term>)
    requires
        all.len() == 3 && r.len() == 3,
        is_text_of(rows, all[0], r[0]),
        is_text_of(rows, all[1], r[1]),
        is_text_of(rows, all[2], r[2]),
    ensures
        are_texts_of(rows, all, r),
{
}

/// What is made of the values of a call is what the walk promises.
proof fn lemma_word_made(
    k: Kql,
    row0: Row,
    k1: Kql,
    after: Kql,
    row1: Row,
    word: Wording,
    of: Seq<Expr>,
    made: Seq<(Term, Type)>,
    r: Worded,
    x: Expressed,
)
    requires
        walks_terms(k, row0, k1, row1, of, made),
        made.len() == of.len(),
        after.s == k1.s && after.work == k1.work,
        reads_alike(k1, after),
        r matches Worded::Without(t, ..) ==> x == Expressed::Value(t, word_type(word)),
        is_the_word(k1.s.follows().says().rows, word, made, r),
        r matches Worded::Is(t) ==> x == Expressed::Value(t, word_type(word)),
    ensures
        walks_word(k, row0, after, row1, word, of, x),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> covered(q, #[trigger] of[i])) implies {
        &&& super::frame::goes_with(unbound(q), k, after)
        &&& row1 == row0
        &&& ready(q, w, k, after) && fits_word(
            q,
            word,
            values_said(q, of),
            types_said(q, of),
            constants_said(q, of),
        ) ==> (x matches Expressed::Value(t, ty) && ty == word_type(word) && no_constant(t.formal())
            && worth_any(
            w,
            t,
            at,
            word_value(q, word, values_said(q, of), types_said(q, of), constants_said(q, of)),
        ))
    } by {
        assert(super::frame::goes_with(unbound(q), k, k1));
        if ready(q, w, k, after) {
            lemma_ready_at(q, w, k, k1, after);
            let vs = values_said(q, of);
            let cs = constants_said(q, of);
            assert forall|i: int| 0 <= i < vs.len() implies (cs[i] matches Some(one)
                ==> #[trigger] vs[i] == just(one)) by {
                if cs[i] is Some {
                    lemma_settled_value(q, of[i]);
                }
            }
            assert forall|i: int| 0 <= i < made.len() implies worth_any(
                w,
                (#[trigger] made[i]).0,
                at,
                vs[i],
            ) && made[i].1 == types_said(q, of)[i] && constant_in(made[i].0) == cs[i] && is_counted(
                made[i].0,
            ) by {
                assert(means_term(made[i], q, w, at, of[i]));
            }
            assert(types_in(made) =~= types_said(q, of));
            assert(constants_in(made) =~= cs);
            assert(are_read(made));
            assert(vs.len() == made.len());
            assert(all_worth(w, at, made, vs));
        }
    }
}

} // verus!

#[verus_verify]
impl Kql<'_> {
    /// `extract(pattern, number, text, typeof(T))`: the group, made a `T`.
    #[verus_spec(r =>
        requires
            all_values(args@),
            args@.len() == 4,
        ensures
            is_part(r),
            exists|inner: Expressed, term: Term| {
                &&& r == Expressed::Value(term, to)
                &&& walks_typed(*old(self), *old(row), *final(self), *final(row),
                    values_of(args@).take(3), to, inner, term)
            },
        decreases args@, 1nat,
    )]
    pub(super) fn extracted_as(
        &mut self,
        name: &str,
        args: &[Argument],
        to: Type,
        row: &mut Row<'_>,
    ) -> Expressed {
        proof_decl! { let ghost (k, row0) = (*self, *row); }
        let three = vstd::slice::slice_subrange(args, 0, 3);
        proof! {
            assert(three@ =~= args@.take(3));
            assert(values_of(three@) =~= values_of(args@).take(3));
        }
        // The rows that the conversion is read from are those before the walk.
        let rows = self.s.followed();
        let all = self.arguments(name, three, row);
        proof_decl! { let ghost (k1, terms) = (*self, all@); }
        let profile = self.s.followed();
        let is_held = to.is(Type::Dyn);
        let word = if is_held {
            Wording::Held
        } else {
            Wording::Extract
        };
        let made = worded(profile, word, name, all);
        proof_decl! {
            let ghost as_made = made;
            let ghost inner = match as_made {
                Worded::Is(t) => Expressed::Value(t, word_type(word)),
                // Nothing fits: the walk promises nothing, as of no value.
                _ => Expressed::Test(arbitrary()),
            };
            let ghost told = match as_made {
                Worded::Is(_) => as_made,
                _ => Worded::Not,
            };
        }
        let term = match made {
            Worded::Is(term) if is_held => term,
            Worded::Is(term) => convert::converted(rows, term, Type::Str, to),
            Worded::Without(_, _, value, because) => {
                if let Argument::Of(of) = &args[2] {
                    leave_unread(&mut self.ignored, of, &value, because);
                }
                texts::nothing_of(to)
            }
            // A literal pattern and number are read.
            Worded::Not => texts::nothing_of(to),
        };
        proof! {
            lemma_word_made(
                k,
                row0,
                k1,
                *self,
                *row,
                word,
                values_of(three@),
                terms,
                told,
                inner,
            );
            assert(walks_typed(k, row0, *self, *row, values_of(args@).take(3), to, inner, term));
        }
        Expressed::Value(term, to)
    }

    /// A call that makes a text of its values or takes one apart.
    #[verus_spec(r =>
        requires
            all_values(args@),
            takes_so_many(word, args@.len()),
        ensures
            is_part(r),
            walks_word(*old(self), *old(row), *final(self), *final(row), word, values_of(args@), r),
        decreases args@, 2nat,
    )]
    #[expect(clippy::collapsible_if, reason = "Verus reads no let chains")]
    pub(super) fn word(
        &mut self,
        word: Wording,
        name: &str,
        args: &[Argument],
        row: &mut Row<'_>,
    ) -> Expressed {
        proof_decl! { let ghost (k, row0) = (*self, *row); }
        let all = self.arguments(name, args, row);
        proof_decl! { let ghost (k1, terms) = (*self, all@); }
        // `strcat` is said of whatever it is given.
        let again = if matches!(word, Wording::Strcat) {
            Vec::new()
        } else {
            copied(&all)
        };
        let profile = self.s.followed();
        let made = worded(profile, word, name, all);
        proof_decl! { let ghost told = made; }
        let r = match made {
            Worded::Is(term) => Expressed::Value(term, type_made(word)),
            Worded::Without(term, number, value, because) => {
                if number < args.len() {
                    if let Argument::Of(of) = &args[number] {
                        leave_unread(&mut self.ignored, of, &value, because);
                    }
                }
                Expressed::Value(term, type_made(word))
            }
            Worded::Not => {
                let (term, ty) = told_calls::said_by_row(profile, name, again);
                Expressed::Value(term, ty)
            }
        };
        proof! { lemma_word_made(k, row0, k1, *self, *row, word, values_of(args@), terms, told, r); }
        r
    }
}

/// The type of what a call makes of texts.
#[verus_spec(r =>
    ensures
        r == word_type(word),
)]
fn type_made(word: Wording) -> Type {
    if matches!(
        word,
        Wording::Split | Wording::Part | Wording::ExtractAll | Wording::Held | Wording::Slice
    ) {
        Type::Dyn
    } else {
        Type::Str
    }
}

/// Some values once more.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < all@.len() ==> plainly((#[trigger] all@[i]).0.formal()),
    ensures
        r@.len() == all@.len(),
        forall|i: int| 0 <= i < r@.len() ==> plainly((#[trigger] r@[i]).0.formal()),
)]
fn copied(all: &[(Term, Type)]) -> Vec<(Term, Type)> {
    let mut out: Vec<(Term, Type)> = Vec::with_capacity(all.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < all@.len() ==> plainly((#[trigger] all@[k]).0.formal()),
            forall|k: int| 0 <= k < i ==> plainly((#[trigger] out@[k]).0.formal()),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(plainly(all@[i as int].0.formal())); }
        out.push((all[i].0.again(), all[i].1));
        i += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{Worded, worded, wording_of};
    use crate::form::{Constant, Term};
    use crate::kql::types::Type;
    use crate::kql::{Dialect, lower, profile};

    /// What a call makes of a column and what the query writes.
    fn made(name: &str, all: Vec<Term>) -> Worded {
        let word = wording_of(name, all.len()).unwrap();
        let all = all.into_iter().map(|one| {
            let ty = match one.as_constant() {
                Some((value, _)) if matches!(value.kind, opentide_mir::Kind::Int(_)) => Type::Long,
                _ => Type::Str,
            };
            (one, ty)
        });
        worded(profile().unwrap(), word, name, all.collect())
    }

    /// `extract_all` is worded: the module is the one the other path wrote.
    #[test]
    fn extract_all_writes_what_it_wrote() {
        let written = |of: &str| {
            let query = format!("SecurityEvent | extend x = {of}");
            let lowered = lower(&query, Dialect::Sentinel);
            lowered.map(|l| l.module.write()).unwrap_or_default()
        };
        let all = r#""dialect":"kusto","case":"exact","group":1,"all":true"#;
        for name in ["extract_all", "extractall"] {
            let made = written(&format!(r#"{name}("(a+)", CommandLine)"#));
            assert!(made.contains(all), "{made}");
        }
        for pattern in ["a+", "(a)(b)", "(a)?b", "(("] {
            let made = written(&format!(r#"extract_all("{pattern}", CommandLine)"#));
            let boxed = r#""box":"extract_all","args":[{"const":""#;
            assert!(made.contains(boxed) && !made.contains(all), "{made}");
        }
    }

    /// The expression that a query writes into `x`, and its own part of the module.
    fn written_as_x(of: &str) -> String {
        let query = format!("SecurityEvent | extend x = {of}");
        let lowered = lower(&query, Dialect::Sentinel);
        let module = lowered.map(|l| l.module.write()).unwrap_or_default();
        let from = module.find(r#"[["x","#).unwrap_or_default();
        let to = module.rfind(r#"]],"at":["#).unwrap_or(module.len());
        module.get(from..to).unwrap_or_default().to_owned()
    }

    /// What `extract` with a `typeof` writes, as written down before the walk read it.
    #[test]
    fn extract_of_a_type_writes_what_it_wrote() {
        for (of, written) in [
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(long))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?[0-9]{1,18}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"int"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*([+-]?[0-9]+|0[xX][0-9a-fA-F]+)[^\\x21-\\x7E]*$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"tolong","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,81]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(int))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?[0-9]{1,9}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"int"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*([+-]?[0-9]+|0[xX][0-9a-fA-F]+)[^\\x21-\\x7E]*$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"toint","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,80]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(int64))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?[0-9]{1,18}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"int"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*([+-]?[0-9]+|0[xX][0-9a-fA-F]+)[^\\x21-\\x7E]*$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"tolong","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,82]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(real))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?([0-9]{1,15}(\\.[0-9]{0,15})?|\\.[0-9]{1,15})([eE][+-]?[0-9]{1,2})?$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"real"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*[+-]?(([0-9][0-9,]*(\\.[0-9,]*)?|\\.[0-9][0-9,]*)([eE][+-]?[0-9]+)?|inf(inity)?|nan)[^\\x21-\\x7E]*$"}],"case":"ascii","dialect":"re2","span":"part","missing":false},{"box":"toreal","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,81]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(double))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?([0-9]{1,15}(\\.[0-9]{0,15})?|\\.[0-9]{1,15})([eE][+-]?[0-9]{1,2})?$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"real"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*[+-]?(([0-9][0-9,]*(\\.[0-9,]*)?|\\.[0-9][0-9,]*)([eE][+-]?[0-9]+)?|inf(inity)?|nan)[^\\x21-\\x7E]*$"}],"case":"ascii","dialect":"re2","span":"part","missing":false},{"box":"toreal","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,83]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(decimal))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?([0-9]{1,15}(\\.[0-9]{0,15})?|\\.[0-9]{1,15})([eE][+-]?[0-9]{1,2})?$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"real"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*[+-]?(([0-9][0-9,]*(\\.[0-9,]*)?|\\.[0-9][0-9,]*)([eE][+-]?[0-9]+)?|inf(inity)?|nan)[^\\x21-\\x7E]*$"}],"case":"ascii","dialect":"re2","span":"part","missing":false},{"box":"toreal","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,84]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(bool))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"eq","values":[{"const":"true"}],"case":"ascii","missing":false},{"const":true}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"eq","values":[{"const":"false"}],"case":"ascii","missing":false},{"const":false}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?0{1,18}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"const":false}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?[0-9]{1,18}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"const":true}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*([+-]?[0-9]+|0[xX][0-9a-fA-F]+)[^\\x21-\\x7E]*$"}],"case":"ascii","dialect":"re2","span":"part","missing":false},{"box":"tobool","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,81]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(boolean))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"eq","values":[{"const":"true"}],"case":"ascii","missing":false},{"const":true}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"eq","values":[{"const":"false"}],"case":"ascii","missing":false},{"const":false}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?0{1,18}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"const":false}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?[0-9]{1,18}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"const":true}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*([+-]?[0-9]+|0[xX][0-9a-fA-F]+)[^\\x21-\\x7E]*$"}],"case":"ascii","dialect":"re2","span":"part","missing":false},{"box":"tobool","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,84]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(string))"#,
                r##"[["x",{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}],"at":[27,83]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(guid))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"lower","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"case":"ascii"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"[0-9a-fA-F]{8}"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"toguid","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,81]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(datetime))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[0-9]{4}-[0-9]{2}-[0-9]{2}[Tt ][0-9]{2}:[0-9]{2}:[0-9]{2}(\\.[0-9]{1,7})?([Zz]|[+-][0-9]{2}:[0-9]{2})$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"time"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[0-9]{4}-[0-9]{2}-[0-9]{2}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"concat","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},{"const":"T00:00:00Z"}]}],"to":"time"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"[0-9]"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"todatetime","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,85]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(date))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[0-9]{4}-[0-9]{2}-[0-9]{2}[Tt ][0-9]{2}:[0-9]{2}:[0-9]{2}(\\.[0-9]{1,7})?([Zz]|[+-][0-9]{2}:[0-9]{2})$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"to":"time"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"^[0-9]{4}-[0-9]{2}-[0-9]{2}$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"concat","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},{"const":"T00:00:00Z"}]}],"to":"time"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"[0-9]"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"todatetime","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,81]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(timespan))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"[0-9]"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"totimespan","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,85]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(time))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]},"op":"regex","values":[{"const":"[0-9]"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"box":"totimespan","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,81]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(dynamic))"#,
                r##"[["x",{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1,"at":[27,84]}"##,
            ),
            (
                r#"extract("v=([0-9a-z]+)", 1, CommandLine, typeof(foo))"#,
                r##"[["x",{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[55,66]}],"pattern":"v=([0-9a-z]+)","dialect":"kusto","case":"exact","group":1},{"const":""}],"at":[27,80]}"##,
            ),
            (
                r#"extract("v=([0-9]+)", 2, CommandLine, typeof(long))"#,
                r##"[["x",{"const":null,"at":[27,78]}"##,
            ),
            (
                r#"extract("v=([0-9]+)", 0, CommandLine, typeof(real))"#,
                r##"[["x",{"choose":[[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[52,63]}],"pattern":"v=([0-9]+)","dialect":"kusto","case":"exact","group":0},{"const":""}]},"op":"regex","values":[{"const":"^[+-]?([0-9]{1,15}(\\.[0-9]{0,15})?|\\.[0-9]{1,15})([eE][+-]?[0-9]{1,2})?$"}],"case":"exact","dialect":"re2","span":"part","missing":false},{"call":"cast","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[52,63]}],"pattern":"v=([0-9]+)","dialect":"kusto","case":"exact","group":0},{"const":""}]}],"to":"real"}],[{"test":{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[52,63]}],"pattern":"v=([0-9]+)","dialect":"kusto","case":"exact","group":0},{"const":""}]},"op":"regex","values":[{"const":"^[^\\x21-\\x7E]*[+-]?(([0-9][0-9,]*(\\.[0-9,]*)?|\\.[0-9][0-9,]*)([eE][+-]?[0-9]+)?|inf(inity)?|nan)[^\\x21-\\x7E]*$"}],"case":"ascii","dialect":"re2","span":"part","missing":false},{"box":"toreal","args":[{"call":"coalesce","args":[{"call":"capture","args":[{"field":"CommandLine","at":[52,63]}],"pattern":"v=([0-9]+)","dialect":"kusto","case":"exact","group":0},{"const":""}]}],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}]],"at":[27,78]}"##,
            ),
            (
                r#"extract("v=([0-9]+)", 1, CommandLine, (typeof(long)))"#,
                r##"[["x",{"box":"extract","args":[{"const":"v=([0-9]+)","at":[35,47]},{"const":1,"at":[49,50]},{"field":"CommandLine","at":[52,63]},{"box":"typeof","args":[{"field":"long","at":[73,77]}],"why":"unresolved","at":[66,78]}],"why":"unsupported","at":[27,80]}"##,
            ),
            (
                r#"extract("v=([0-9]+)", 1, CommandLine, typeof((long)))"#,
                r##""##,
            ),
        ] {
            assert_eq!(written_as_x(of), written, "{of}");
        }
    }

    #[test]
    fn a_name_is_worded_by_how_many_values_it_has() {
        for (name, counts) in [
            ("strcat", &[1, 2, 3, 4][..]),
            ("strcat_delim", &[3, 4]),
            ("split", &[2, 3]),
            ("substring", &[2, 3]),
            ("replace_string", &[3]),
            ("replace_regex", &[3]),
            ("replace", &[3]),
            ("trim", &[2]),
            ("trim_start", &[2]),
            ("trim_end", &[2]),
            ("extract", &[3]),
            ("extract_all", &[2]),
            ("extractall", &[2]),
            ("strlen", &[]),
        ] {
            for count in 0..5 {
                let is_one = wording_of(name, count).is_some();
                assert_eq!(is_one, counts.contains(&count), "{name} of {count}");
            }
        }
    }

    #[test]
    fn what_shapes_an_answer_is_written_in_the_query() {
        let (s, t) = (|| Term::field("s", None), || Term::field("t", None));
        let int = |n: i64| Term::constant(Constant::Int(n));
        let is = |made: Worded| matches!(made, Worded::Is(_));
        assert!(is(made("split", vec![s(), Term::text(",")])));
        assert!(!is(made("split", vec![s(), Term::text("")])));
        assert!(!is(made("split", vec![s(), t()])));
        assert!(is(made("split", vec![s(), Term::text(","), int(1)])));
        assert!(!is(made("split", vec![s(), Term::text(","), t()])));
        assert!(is(made("substring", vec![s(), int(0), int(3)])));
        assert!(!is(made("substring", vec![s(), int(-1)])));
        assert!(is(made("trim", vec![Term::text("x"), s()])));
        assert!(!is(made("trim", vec![Term::text("(x)"), s()])));
        assert!(!is(made("replace_string", vec![s(), t(), Term::text("")])));
    }

    #[test]
    fn replace_has_its_text_last() {
        let shown = |made: Worded| match made {
            Worded::Is(term) => format!("{:?}", term.draft()),
            _ => String::new(),
        };
        let s = || Term::field("s", None);
        let (b, dash) = (|| Term::text("b"), || Term::text("-"));
        let first = shown(made("replace_regex", vec![s(), b(), dash()]));
        assert!(first.contains("replace"));
        assert_eq!(first, shown(made("replace", vec![b(), dash(), s()])));
    }

    #[test]
    fn what_an_answer_does_not_depend_on_is_said() {
        let (s, t) = (|| Term::field("s", None), || Term::field("t", None));
        let group = Term::constant(Constant::Int(2));
        for call in [
            made("replace_string", vec![s(), Term::text(""), t()]),
            made("extract", vec![Term::text("(a)"), group, t()]),
        ] {
            let Worded::Without(_, 2, value, _) = call else {
                panic!("the third is left out");
            };
            assert!(format!("{:?}", value.draft()).contains("\"t\""));
        }
        // A group that the pattern has not is the empty text.
        let group = Term::constant(Constant::Int(2));
        let Worded::Without(none, ..) = made("extract", vec![Term::text("(a)"), group, t()]) else {
            panic!("there is no such group");
        };
        let empty = crate::kql::texts::nothing_of(Type::Str);
        assert_ne!(
            format!("{:?}", empty.draft()),
            format!("{:?}", crate::kql::texts::nothing_of(Type::Long).draft())
        );
        assert_eq!(
            format!("{:?}", none.draft()),
            format!("{:?}", empty.draft())
        );
        // What is left is the text, not what is looked for in it.
        let Worded::Without(left, ..) = made("replace_string", vec![s(), Term::text(""), t()])
        else {
            panic!("nothing is replaced");
        };
        let left = format!("{:?}", left.draft());
        assert!(left.contains("\"s\"") && !left.contains("\"t\""), "{left}");
    }

    #[test]
    fn every_match_of_a_pattern_that_can_match_nothing_is_a_box() {
        let query = "datatable(s:string)['a'] | project x=CALL";
        for (call, boxed) in [
            (r#"replace_regex(s, @"\s*", "")"#, true),
            (r#"extract_all(@"(\b)", s)"#, true),
            (r#"extract(@"[^]]+", 0, s)"#, true),
            (r#"replace_regex(s, @"\s+", "")"#, false),
            (r#"extract(@"\s*", 0, s)"#, false),
        ] {
            let lowered = lower(&query.replace("CALL", call), Dialect::Sentinel).unwrap();
            let module = lowered.module.write();
            assert_eq!(module.contains("\"box\":"), boxed, "{call}: {module}");
        }
    }

    #[test]
    fn a_box_has_the_values_as_they_were_written() {
        let query = "datatable(s:string,t:string)['a','b'] | project x=CALL";
        for (call, is) in [
            (
                "split(s, t)",
                r#""box":"split","args":[{"field":"s"},{"field":"t"}],"why""#,
            ),
            (
                "substring(t, -1, 2)",
                r#""box":"substring","args":[{"field":"t"},{"const":-1},{"const":2}],"why""#,
            ),
            (
                "trim('(x)', s)",
                r#""box":"trim","args":[{"const":"(x)"},{"field":"s"}],"why""#,
            ),
        ] {
            let lowered = lower(&query.replace("CALL", call), Dialect::Sentinel).unwrap();
            let written = lowered.module.write();
            // Without the places in the query.
            let mut parts = written.split(",\"at\":[");
            let mut module = parts.next().unwrap_or_default().to_owned();
            for part in parts {
                module.push_str(part.split_once(']').unwrap().1);
            }
            assert!(module.contains(is), "{call}: {module}");
        }
    }
}
