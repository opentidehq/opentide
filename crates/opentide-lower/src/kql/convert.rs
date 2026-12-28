//! Terms made of terms already made: conversions, the rows of the profile, and
//! what a constant or a column says of itself. Nothing here reads the tree.
//!
//! Verus: pending #5243

use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Kind as Is, Value as Held, cast};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use opentide_semantics::words::{Fraction, Kind};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

#[cfg(verus_keep_ghost)]
use super::compared::{beside_of, conv, cut, real_constant, real_whole, written_real};
use super::literal;
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{as_written, asks, converted as value_converted, counted};
#[cfg(verus_keep_ghost)]
use super::meaning::{loose, number_type, whole_type};
#[cfg(verus_keep_ghost)]
use super::own::{constant_in, constant_int, constant_text};
use super::rows::{given, made, of_row};
use super::types::Type;
use crate::exabeam::glyphs;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Json, Op, Plan, Predicate, Term, Why, list, under,
};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    argument_worth, lemma_boxed_worth_any, lemma_plain_worth_any, unknown_box,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::value_in;
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as FoldCase;

/// A name in two parts: `string::long`.
#[verus_spec(r =>
    ensures
        r@ == one@ + "::"@ + other@,
)]
pub(super) fn joined_name(one: &str, other: &str) -> String {
    let mut out = String::new();
    out.push_str(one);
    out.push_str("::");
    out.push_str(other);
    out
}

/// A name with a number: `window::1`.
#[verus_spec(r =>
    ensures
        r@ == counted(of@, number as nat),
)]
pub(super) fn numbered(of: &str, number: usize) -> String {
    joined_name(of, &decimal_of(number as u64))
}

/// Whether a text begins with another.
#[verus_spec(r =>
    ensures
        r == (with@.len() <= text@.len() && text@.take(with@.len() as int) == with@),
)]
pub(super) fn begins(text: &str, with: &str) -> bool {
    glyphs::starts(text, with)
}

/// Whether a text ends with another.
// unproved(no-promise): a sign of where to look, which no contract reads
#[verus_verify]
pub(super) fn ends(text: &str, with: &str) -> bool {
    let (all, own) = (glyphs::characters(text), glyphs::characters(with));
    if all.len() < own.len() {
        return false;
    }
    let from = all.len() - own.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from + own@.len() == all@.len(),
            all@.len() <= usize::MAX,
            i <= own@.len(),
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        if all[from + i] != own[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// A whole number as a text.
fn written_whole(of: i64) -> String {
    of.to_string()
}

/// The `int` that a text writes.
fn parsed_int(text: &str) -> Option<i32> {
    text.parse().ok()
}

/// The `long` that a text writes.
fn parsed_long(text: &str) -> Option<i64> {
    text.parse().ok()
}

/// A text with the letters of ASCII in lower case.
#[verus_spec(r =>
    ensures
        r@ == fold(FoldCase::Ascii, text@),
)]
pub(super) fn lowercased(text: &str) -> String {
    glyphs::lower(text)
}

/// The bits of a real number with the other sign.
fn negated_bits(bits: u64) -> f64 {
    -f64::from_bits(bits)
}

/// The greatest number up to which a real holds every whole one.
const EVERY_WHOLE: i64 = 1 << 53;

/// A value as another type, as the profile's row of the pair says.
// STUB: proved in convert.rs's own branch; this contract stands.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        plainly(r.formal()),
        forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, term, at, may)
                ==> worth_any(w, r, at, as_written(value_converted(q, may, from, to), from, to, constant_in(term))),
)]
pub(super) fn converted(profile: &Profile, term: Term, from: Type, to: Type) -> Term {
    if from.is(to) || matches!(to, Type::Unknown | Type::Dyn) {
        return term;
    }
    // A real that is a constant is written as one, `5.0`: its text says so. A
    // real does not hold every larger whole number, which stays as it is.
    if from.is_whole()
        && matches!(to, Type::Real)
        && let Some(whole) = whole_of(&term)
        && (-EVERY_WHOLE..=EVERY_WHOLE).contains(&whole)
    {
        return Term::constant(Constant::Real(real_from(whole)));
    }
    // A module's number is whole or not by itself.
    if from.is_whole() && matches!(to, Type::Long | Type::Real) {
        return term;
    }
    if let Some(made) = constant_as(&term, from, to) {
        return Term::constant(made);
    }
    let from = if from.is_loose() { Type::Dyn } else { from };
    let name = joined_name(from.name(), to.name());
    made(profile, "conversion", &name, vec![given(term)])
}

// unproved(pending #5243)
/// A constant as a constant of another type, where that can be told here.
fn constant_as(term: &Term, from: Type, to: Type) -> Option<Constant> {
    match term.as_constant() {
        Some((value, None)) => match &value.kind {
            Is::Null if matches!(to, Type::Str) => Some(Constant::Text(String::new())),
            Is::Null => Some(Constant::Missing),
            Is::Str(text) => text_as(text, to),
            Is::Int(n) if matches!(to, Type::Str) => Some(Constant::Text(written_whole(*n))),
            Is::Bool(b) if matches!(to, Type::Str) => Some(Constant::Text(bool_text(*b, from))),
            _ => None,
        },
        _ => None,
    }
}

/// A constant text as a constant of another type.
// unproved(pending #5243)
fn text_as(text: &str, to: Type) -> Option<Constant> {
    match to {
        Type::Time => Some(Constant::Time(literal::datetime(text)?)),
        Type::Span => Some(Constant::Duration(literal::timespan(text)?)),
        Type::Int => Some(Constant::Int(i64::from(parsed_int(text)?))),
        Type::Long => Some(Constant::Int(parsed_long(text)?)),
        Type::Bool => Some(Constant::Bool(bool_of(text)?)),
        Type::Guid if is_guid(text) => Some(Constant::Text(lowercased(text))),
        Type::Guid if is_no_guid(text) => Some(Constant::Missing),
        _ => None,
    }
}

/// Whether Kusto reads no guid from a text: every way of writing one that it
/// reads has 32 hexadecimal digits at least.
// unproved(pending #5243)
fn is_no_guid(text: &str) -> bool {
    let mut digits: usize = 0;
    for c in text.chars() {
        if c.is_ascii_hexdigit() {
            digits = digits.saturating_add(1);
        }
    }
    digits < 32
}

/// Whether a text is a guid written with its dashes, in any letter case.
// unproved(pending #5243)
fn is_guid(text: &str) -> bool {
    let mut count = 0;
    for c in text.chars() {
        let dash = count == 8 || count == 13 || count == 18 || count == 23;
        let fits = if dash {
            c == '-'
        } else {
            c.is_ascii_hexdigit()
        };
        if !fits {
            return false;
        }
        count += 1;
    }
    count == 36
}

/// The `bool` that a text writes, in any letter case.
fn bool_of(text: &str) -> Option<bool> {
    let lower = lowercased(text);
    if lower.as_str() == "true" {
        Some(true)
    } else if lower.as_str() == "false" {
        Some(false)
    } else {
        None
    }
}

/// A `bool` as KQL writes it as a text: `True` of the type `bool`, `true` in
/// a `dynamic`.
fn bool_text(of: bool, from: Type) -> String {
    let text = match (of, from.is_loose()) {
        (true, false) => "True",
        (false, false) => "False",
        (true, true) => "true",
        (false, true) => "false",
    };
    text.to_owned()
}

/// Whether a value of one type has to be converted to stand beside one of
/// another: one of several types stays, and a whole number is a number of
/// either kind.
#[verus_spec(r =>
    ensures
        r == !(loose(from) || from == to || whole_type(from) && number_type(to)),
)]
pub(super) fn converts(from: Type, to: Type) -> bool {
    !(from.is_loose() || from.is(to) || from.is_whole() && to.is_number())
}

/// The values of a list as Kusto compares them with a value of a type: each
/// element of a constant list, and each value of another type, as one of that
/// type. Beside a text a null is left out.
// unproved(pending #5243)
pub(super) fn elements_as(
    profile: &Profile,
    values: Vec<(Term, Type)>,
    to: Type,
) -> Vec<(Term, Type)> {
    let mut out = Vec::with_capacity(values.len());
    for (value, ty) in values {
        if let Some(list) = elements_of_list(profile, &value, to) {
            put_list(list, to, &mut out);
        } else if is_dropped(&value, to) {
            // It matches nothing.
        } else if converts(ty, to) {
            out.push((one_as(profile, value, ty, to), to));
        } else {
            out.push((value, ty));
        }
    }
    out
}

/// The elements of a constant list, each converted; `None` for any other value,
/// and for a list that is of that type already.
// unproved(pending #5243)
fn elements_of_list(profile: &Profile, of: &Term, to: Type) -> Option<Vec<Term>> {
    let (value, None) = of.as_constant()? else {
        return None;
    };
    let Is::List(all) = &value.kind else {
        return None;
    };
    let mut elements = Vec::with_capacity(all.len());
    let mut changed = false;
    let mut i = 0;
    while i < all.len() {
        if is_left_out(&all[i], to) {
            changed = true;
        } else if let Some(made) = element_as(profile, &all[i], to) {
            elements.push(made);
            changed = true;
        } else {
            elements.push(Term::constant(Constant::Json(crate::form::copy(&all[i]))));
        }
        i += 1;
    }
    changed.then_some(elements)
}

// unproved(pending #5243)
/// An element of a constant list as a value of a type; `None` where it stays.
fn element_as(profile: &Profile, of: &Json, to: Type) -> Option<Term> {
    let (term, from) = match &of.kind {
        Is::Str(text) => (Term::text(text), Type::Str),
        Is::Int(n) => (Term::constant(Constant::Int(*n)), Type::Long),
        Is::Bool(b) => (Term::constant(Constant::Bool(*b)), Type::Bool),
        Is::Real(bits) => (
            Term::constant(Constant::Real(f64::from_bits(*bits))),
            Type::Real,
        ),
        _ => return None,
    };
    converts(from, to).then(|| one_as(profile, term, from, to))
}

/// A value of a list as one of a type: a constant where that can be told here.
// STUB: proved against the meaning when that has what Kusto answers.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        plainly(r.formal()),
        forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(
                w,
                term,
                at,
                may,
            ) && to == Type::Str && !real_constant(term, from) ==> worth_any(
                w,
                r,
                at,
                conv(q, may, from, to, constant_in(term)),
            ),
)]
pub(super) fn one_as(profile: &Profile, term: Term, from: Type, to: Type) -> Term {
    // A whole constant typed as a real, `toreal(5)`, is written as one: `5.0`.
    let term = match (from, to, whole_of(&term)) {
        (Type::Real, Type::Str, Some(whole)) => Term::constant(Constant::Real(real_from(whole))),
        _ => term,
    };
    let is_real = matches!((from, to), (Type::Real, Type::Str)) && term.as_constant().is_some();
    match cast_constant(&term, to) {
        Some(made) => Term::constant(made),
        // Kusto writes an exponent where the row of the pair does not.
        None if is_real => of_row(None, "tostring", vec![given(term)], Why::Unsupported),
        None if matches!((from, to), (Type::Real, Type::Bool)) => {
            let whole = converted(profile, term, from, Type::Long);
            converted(profile, whole, Type::Long, to)
        }
        None => converted(profile, term, from, to),
    }
}

/// The constant that a number or a `bool` is as another type, where the row of
/// the pair would write an expression.
#[verus_spec(r =>
    ensures
        to == Type::Long && written_real(*of) && real_whole(constant_in(*of)) ==> (r matches Some(c)
            && value_in(c) == Some(cut(constant_in(*of)->0))),
)]
pub(super) fn cast_constant(of: &Term, to: Type) -> Option<Constant> {
    proof! { reveal(form::constant); }
    // A time and a duration are texts in a constant, which nothing here casts.
    let (value, _) = of.as_constant()?;
    match (&value.kind, to) {
        (Is::Null, Type::Str) => Some(Constant::Text(String::new())),
        (Is::Real(bits), Type::Str) => Some(Constant::Text(real_text(*bits)?)),
        (Is::Real(bits), Type::Int) => Some(Constant::Int(whole_part(*bits)?)),
        (Is::Real(bits), Type::Long) => Some(Constant::Int(long_part(*bits)?)),
        // The fraction is cut first, which `tobool` does not do.
        (Is::Real(bits), Type::Bool) => Some(Constant::Bool(at_least_one(*bits))),
        (Is::Bool(b), Type::Int | Type::Long | Type::Real) => Some(Constant::Int(i64::from(*b))),
        (Is::Int(n), Type::Bool) => Some(Constant::Bool(*n != 0)),
        _ => None,
    }
}

/// Whether a real number is 1 or more, or -1 or less.
// unproved(no-promise): which constant it is, no contract says
#[verus_verify]
const fn at_least_one(bits: u64) -> bool {
    // Without its sign a double's bits are in the order of its size, and those
    // above infinity's are no number.
    let size = bits & 0x7fff_ffff_ffff_ffff;
    0x3ff0_0000_0000_0000 <= size && size <= 0x7ff0_0000_0000_0000
}

/// A whole number as the nearest real.
#[expect(
    clippy::cast_precision_loss,
    reason = "a real is what the value is typed as"
)]
// unproved(pending #5243)
fn real_from(whole: i64) -> f64 {
    whole as f64
}

/// A real number without its fraction, as far as the row `real::long` casts one.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> cut(Value::Real(bits)) == Value::Int(n as int),
        r is None ==> !(cut(Value::Real(bits)) is Int),
)]
fn long_part(bits: u64) -> Option<i64> {
    match cast(&Held::Real(bits), Kind::Int, None, Fraction::Cut) {
        Held::Int(n) => Some(n),
        _ => None,
    }
}

/// A real number without its fraction, as far as the row `real::int` casts one.
#[verus_verify]
fn whole_part(bits: u64) -> Option<i64> {
    let n = long_part(bits)?;
    match i32::try_from(n) {
        Ok(_) => Some(n),
        Err(_) => None,
    }
}

/// A real number as KQL writes it as a text, where Rust is known to write it the
/// same: a smaller one has an exponent in KQL, and of a larger one it is not known.
// unproved(library): `format!` writes the digits
#[verus_verify(external_body)]
fn real_text(bits: u64) -> Option<String> {
    let of = f64::from_bits(bits);
    let plain = of == 0.0 || (1e-4..1e15).contains(&of.abs());
    plain.then(|| format!("{of:?}"))
}

// unproved(pending #5243)
/// Adds the converted elements of a list: one constant list where they all are
/// constants, else each a value.
fn put_list(elements: Vec<Term>, to: Type, out: &mut Vec<(Term, Type)>) {
    let mut constants = Vec::with_capacity(elements.len());
    let mut i = 0;
    while i < elements.len() {
        let Some((value, None)) = elements[i].as_constant() else {
            break;
        };
        constants.push(crate::form::copy(value));
        i += 1;
    }
    if constants.len() == elements.len() {
        let all = Term::constant(Constant::Json(list(constants)));
        out.push((all, Type::Dyn));
    } else {
        for element in elements {
            out.push((element, to));
        }
    }
}

// unproved(pending #5243)
/// Whether a value of a list matches nothing and is left out: a null beside a
/// text, and beside a guid a text that is none. A null written beside a guid
/// stays: it leaves `!in` unknown.
fn is_left_out(of: &Json, to: Type) -> bool {
    match &of.kind {
        Is::Null => matches!(to, Type::Str),
        Is::Str(text) => matches!(to, Type::Guid) && is_no_guid(text),
        _ => false,
    }
}

/// [`is_left_out`] of a term that is a constant.
// unproved(pending #5243)
fn is_dropped(of: &Term, to: Type) -> bool {
    match of.as_constant() {
        Some((value, None)) => is_left_out(value, to),
        _ => false,
    }
}

/// [`has_null`] of values with their types.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < values@.len() && null_in((#[trigger] values@[i]).0),
)]
pub(super) fn has_null_among(values: &[(Term, Type)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|k: int| 0 <= k < i ==> !null_in((#[trigger] values@[k]).0),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if holds_null(&values[i].0) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a value of a list, or an element of a constant one, is null.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < values@.len() && null_in(#[trigger] values@[i]),
)]
pub(super) fn has_null(values: &[Term]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|k: int| 0 <= k < i ==> !null_in(#[trigger] values@[k]),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        if holds_null(&values[i]) {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a term is written as the constant null, or as a constant list with
/// one in it.
pub(super) open spec fn null_in(of: Term) -> bool {
    &&& !(get(of.formal(), "type"@) matches Some(formal::Json::Str(_)))
    &&& get(of.formal(), "const"@) matches Some(j) && (j is Null || (j matches formal::Json::List(
        all,
    ) && exists|k: int| 0 <= k < all.len() && (#[trigger] all[k]) is Null))
}

} // verus!

/// Whether a term is the constant null or a constant list with one in it.
#[verus_spec(r =>
    ensures
        r == null_in(*of),
)]
fn holds_null(of: &Term) -> bool {
    let Some((value, None)) = of.as_constant() else {
        return false;
    };
    proof! { crate::made::lemma_json(*value); }
    match &value.kind {
        Is::Null => true,
        Is::List(all) => {
            proof_decl! { let ghost written = json(*value)->List_0; }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    written.len() == all@.len(),
                    json(*value) == formal::Json::List(written),
                    get(of.formal(), "const"@) == Some(json(*value)),
                    !(get(of.formal(), "type"@) matches Some(formal::Json::Str(_))),
                    forall|k: int| 0 <= k < all@.len() ==> #[trigger] written[k] == json(all@[k]),
                    forall|k: int| 0 <= k < i ==> !((#[trigger] written[k]) is Null),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                if matches!(all[i].kind, Is::Null) {
                    proof! { assert(written[i as int] is Null); }
                    return true;
                }
                proof! { assert(written[i as int] == json(all@[i as int])); }
                i += 1;
            }
            false
        }
        _ => false,
    }
}

// unproved(pending #5243): the meaning gives `-i` of an `int` column its
// own type, and Kusto a `long`
/// `-x`.
pub(super) fn negative(profile: &Profile, term: Term, ty: Type) -> (Term, Type) {
    if let Some(minus) = minus_of(&term) {
        return (Term::constant(minus), ty);
    }
    let (term, ty) = if ty.is_loose() {
        (converted(profile, term, ty, Type::Real), Type::Real)
    } else if matches!(ty, Type::Int) {
        // Of an `int` that is no constant, a `long`.
        (term, Type::Long)
    } else {
        (term, ty)
    };
    let minus_one = Term::constant(Constant::Int(-1));
    (Term::call("multiply", vec![term, minus_one]), ty)
}

// unproved(pending #5243)
/// A constant number with the other sign, where there is one.
fn minus_of(term: &Term) -> Option<Constant> {
    match term.as_constant() {
        Some((value, kind)) => match &value.kind {
            Is::Int(n) if kind.is_none() && *n != i64::MIN => Some(Constant::Int(-*n)),
            Is::Real(bits) => Some(Constant::Real(negated_bits(*bits))),
            _ => None,
        },
        None => None,
    }
}

// unproved(pending #5243)
/// The test that a term of a `bool` is, negated where asked.
pub(super) fn negated_test(made: Term, negated: bool) -> Predicate {
    let test = match under(made.draft(), "bool") {
        Some(test) => Predicate::from_json(crate::form::copy(test)),
        None => Predicate::truth(made.again()),
    };
    if negated { Predicate::not(test) } else { test }
}

/// The text a value is, where it is one.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> json(*of) == formal::Json::Str(t@),
        r is None ==> !(of.kind is Str),
)]
pub(super) fn as_text(of: &Json) -> Option<&str> {
    match &of.kind {
        Is::Str(text) => Some(text),
        _ => None,
    }
}

/// The constant text of a term, where it is one.
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> constant_text(*term) == Some(t@),
        r is None ==> constant_text(*term) is None,
)]
pub(super) fn text_of(term: &Term) -> Option<&str> {
    match term.as_constant() {
        Some((value, None)) => as_text(value),
        _ => None,
    }
}

/// The whole number a term is, where it is one.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> constant_int(*term) == Some(n as int),
        r is None ==> constant_int(*term) is None,
)]
pub(super) fn whole_of(term: &Term) -> Option<i64> {
    match term.as_constant() {
        Some((value, None)) => match value.kind {
            Is::Int(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// The texts of a constant that is a text or a list of texts alone.
#[verus_spec(r =>
    ensures
        constant_in(*term) matches Some(Value::Str(s)) ==> (r matches Some(all) && all@.len() == 1
            && all@[0]@ == s),
)]
pub(super) fn texts_of(term: &Term) -> Option<Vec<&str>> {
    proof! { reveal(form::constant); }
    let (value, None) = term.as_constant()? else {
        return None;
    };
    match &value.kind {
        Is::Str(text) => Some(vec![text.as_str()]),
        Is::List(all) => {
            proof! { crate::made::lemma_json(*value); }
            let mut texts = Vec::with_capacity(all.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    !(constant_in(*term) matches Some(Value::Str(_))),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                texts.push(as_text(&all[i])?);
                i += 1;
            }
            Some(texts)
        }
        _ => None,
    }
}

/// Whether a term is a column, a constant or the whole row, and so holds
/// nothing else of the query.
#[verus_verify]
pub(super) fn is_plain_value(term: &Term) -> bool {
    under(term.draft(), "field").is_some()
        || under(term.draft(), "const").is_some()
        || under(term.draft(), "row").is_some()
}

/// Whether a term is the whole row, `*`.
#[verus_spec(r =>
    ensures
        r == (get(term.formal(), "row"@) is Some),
)]
pub(super) fn on_row(term: &Term) -> bool {
    under(term.draft(), "row").is_some()
}

/// What a value has under a name, and nothing for a list: `get` alone would look
/// in each of its elements, and `least` of one value is that value, but for a list
/// of several, which it has none for.
pub(super) fn member(of: Term, name: Term) -> Term {
    Term::call("get", vec![Term::call("least", vec![of]), name])
}

// unproved(pending #5243): a row of the profile reads it, which the
// meaning of `a[b]` does not allow
/// The element of a list with a number. A column that has a list of one reads as
/// its element, so a call that is of a list makes it one again; no module can tell
/// the two, and an array is what a query means that asks for its first element.
/// Where they can be told apart it is a list or nothing: `get` alone would give a
/// value that is no list for the numbers 0 and -1. What `split` gives is always a list
/// and is not asked, as each question takes room that a module has little of.
pub(super) fn nth(profile: &Profile, of: Term, number: Term) -> Term {
    if !is_exact(of.draft()) {
        Term::call("get", vec![whole_list(of), number])
    } else if is_past_one(&number) || calls(of.draft(), "split") {
        Term::call("get", vec![of, number])
    } else {
        let given = vec![given(in_a_list(of)), given(number)];
        made(profile, "conversion", "dynamic::element", given)
    }
}

// unproved(pending #5243)
/// The list of one value. What a row wrote once is already the first of a list of
/// one ([`crate::fill::once`]), and that list is taken as it is.
fn in_a_list(of: Term) -> Term {
    match list_it_is_first_of(of.draft()) {
        Some(all) => Term::from_json(crate::form::copy(all)),
        None => Term::call("list", vec![of]),
    }
}

/// The list of one that a value is the first element of: `get(all, 0)`, where
/// `all` maps a list of one.
fn list_it_is_first_of(of: &Json) -> Option<&Json> {
    let [all, number] = arguments(of, "get")? else {
        return None;
    };
    if !matches!(under(number, "const")?.kind, Is::Int(0)) {
        return None;
    }
    let [mapped] = arguments(all, "list_map")? else {
        return None;
    };
    let mut mapped = mapped;
    while let Some([inner]) = arguments(mapped, "list_map") {
        mapped = inner;
    }
    let [_] = arguments(mapped, "list")? else {
        return None;
    };
    Some(all)
}

/// The arguments of a draft that is a call of this function.
fn arguments<'j>(of: &'j Json, name: &str) -> Option<&'j [Json]> {
    if !calls(of, name) {
        return None;
    }
    match &under(of, "args")?.kind {
        Is::List(args) => Some(args),
        _ => None,
    }
}

/// Whether a number is one that a value that is no list has nothing for.
fn is_past_one(number: &Term) -> bool {
    matches!(whole_of(number), Some(n) if n != 0 && n != -1)
}

/// `a[b]`: a member of a bag or an element of a list, by what the index is.
// unproved(pending #5243)
pub(super) fn element(profile: &Profile, object: Term, index: (Term, Type)) -> Term {
    let (index, ty) = index;
    if ty.is_loose() {
        let is_text = Term::call("type_of", vec![index.again()]);
        let text = vec![Term::text("string")];
        let is_text = Predicate::test(is_text, Op::Eq(None), text, Truth::False);
        let named = member(object.again(), index.again());
        let numbered = nth(profile, object, index);
        Term::choose(vec![(is_text, named)], Some(numbered))
    } else if ty.is_whole() || matches!(ty, Type::Bool) {
        // A `bool` is the index 1 or 0, also into a bag, which has none.
        let index = converted(profile, index, ty, Type::Long);
        nth(profile, object, index)
    } else {
        member(object, converted(profile, index, ty, Type::Str))
    }
}

// unproved(pending #5243)
/// A column as the values of a list: converted where its type is another than
/// the tested value's. A null stays none, also as a text.
pub(super) fn column(profile: &Profile, name: &str, ty: Type, to: Option<Type>) -> (Term, Type) {
    let field = Term::field(name, None);
    let Some(to) = to.filter(|to| converts(ty, *to)) else {
        return (field, ty);
    };
    let there = Predicate::present(field.again());
    let made = one_as(profile, field, ty, to);
    (Term::choose(vec![(there, made)], None), to)
}

/// The aggregate that makes a list of a column's values.
pub(super) fn set_of(name: &str, of: Term, ty: Type) -> Aggregate {
    let of = Aggregate::new(name, Agg::Set(of));
    if ty.is_loose() {
        of.with("elements", "each")
    } else {
        of
    }
}

/// A list as it is, and any other value as a list of it.
pub(super) fn whole_list(of: Term) -> Term {
    Term::call("slice", vec![of, Term::constant(Constant::Int(0))])
}

// unproved(pending #5243)
/// The elements that `mv-apply` makes rows of: a list's, and of a bag one for each
/// of its keys, none for an empty one. A column's bag may be a list of one that
/// holds it, which is what a query of an event's arrays means: it is one element.
pub(super) fn elements_of(of: Term) -> Term {
    let empty = Predicate::test(
        Term::call("to_json", vec![of.again()]),
        Op::Eq(None),
        vec![Term::text("{}")],
        Truth::False,
    );
    let none = Term::constant(Constant::Json(list(Vec::new())));
    if !is_exact(of.draft()) {
        return Term::choose(vec![(empty, none)], Some(of));
    }
    // A list stays as it is, also one of a single bag, which `entries` may read
    // as the bag. A list's text begins with a bracket, and a text's with a quote.
    let is_list = Predicate::test(
        Term::call("to_json", vec![of.again()]),
        Op::Prefix(Case::Exact.into()),
        vec![Term::text("[")],
        Truth::False,
    );
    let entries = Term::call("entries", vec![of.again()]);
    let entries = Term::call("coalesce", vec![entries, of.again()]);
    Term::choose(vec![(is_list, of), (empty, none)], Some(entries))
}

// unproved(pending #5243)
/// Whether a list of one is told from its element: what makes a list or takes a
/// part of a value gives it as it is, and a column does not.
pub(super) fn is_exact(of: &Json) -> bool {
    if let Some(cases) = under(of, "choose") {
        return cases_are_exact(cases) && else_is_exact(of);
    }
    let Some(name) = under(of, "call") else {
        return under(of, "const").is_some() || under(of, "box").is_some();
    };
    let Is::Str(name) = &name.kind else {
        return false;
    };
    if gives_as_it_is(name) {
        return true;
    }
    if name.as_str() != "coalesce" {
        return false;
    }
    let Some(args) = under(of, "args") else {
        return true;
    };
    let Is::List(args) = &args.kind else {
        return true;
    };
    // A text read as JSON, and itself where it is none: that is no list.
    (!args.is_empty() && calls(&args[0], "parse_json")) || all_exact(args)
}

/// Whether a call of this function gives a list as it is.
fn gives_as_it_is(name: &str) -> bool {
    name == "get"
        || name == "split"
        || name == "parse_json"
        || name == "list"
        || name == "slice"
        || name == "capture"
}

/// Whether what each case of a `choose` gives is exact.
fn cases_are_exact(cases: &Json) -> bool {
    let Is::List(cases) = &cases.kind else {
        return false;
    };
    let mut i = 0;
    while i < cases.len() {
        let Is::List(case) = &cases[i].kind else {
            return false;
        };
        if case.is_empty() || !is_exact(&case[case.len() - 1]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether what a `choose` gives where no case holds is exact.
fn else_is_exact(of: &Json) -> bool {
    match under(of, "else") {
        Some(other) => is_exact(other),
        None => true,
    }
}

/// Whether each of these is exact.
fn all_exact(all: &[Json]) -> bool {
    let mut i = 0;
    while i < all.len() {
        if !is_exact(&all[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a draft is a call of this function.
fn calls(of: &Json, name: &str) -> bool {
    match under(of, "call") {
        Some(called) => match &called.kind {
            Is::Str(called) => called.as_str() == name,
            _ => false,
        },
        None => false,
    }
}

verus! {

/// A term that is read as a text comes to it.
proof fn lemma_plain_text(w: World, of: Term, at: Scope, text: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Const(Value::Str(text)),
    ensures
        worth_any(w, of, at, just(Value::Str(text))),
{
    lemma_plain_worth_any(w, of, means::Term::Const(Value::Str(text)), at);
}

} // verus!

/// What reads a parameter of the query that has no value.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger]
            worth_any(
                w,
                r,
                at,
                unknown_box(w.env, "a parameter of the query"@, seq![just(Value::Str(name@))]),
            ),
)]
pub(super) fn unset(name: &str) -> Term {
    let text = Term::text(name);
    proof_decl! { let ghost written = text; }
    let of = Boxed::new(
        "a parameter of the query",
        Why::Unresolved,
        vec![Argument::Of(text)],
    );
    let r = Term::boxed(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger]
            worth_any(
                w,
                r,
                at,
                unknown_box(w.env, "a parameter of the query"@, seq![just(Value::Str(name@))]),
            ) by {
            let args = seq![just(Value::Str(name@))];
            lemma_plain_text(w, written, at, name@);
            assert(argument_worth(w, of.args@[0], at, args[0]));
            lemma_boxed_worth_any(w, r, of, at, args);
        }
    }
    r
}

/// What a dynamic value is converted to beside a value of a type.
#[verus_spec(r =>
    returns
        beside_of(ty),
)]
pub(super) const fn beside(ty: Type) -> Type {
    match ty {
        Type::Int => Type::Long,
        Type::Guid => Type::Str,
        other => other,
    }
}

/// What follows the last `_` of a name.
fn suffix_of(name: &str) -> Option<&str> {
    match name.rsplit_once('_') {
        Some((_, suffix)) => Some(suffix),
        None => None,
    }
}

// unproved(pending #5243)
/// A custom table's column says its type in its name.
pub(super) fn custom(name: &str) -> Type {
    if let Some(suffix) = suffix_of(name) {
        if suffix == "s" {
            return Type::Str;
        }
        if suffix == "d" {
            return Type::Real;
        }
        if suffix == "b" {
            return Type::Bool;
        }
        if suffix == "t" {
            return Type::Time;
        }
        if suffix == "g" {
            return Type::Guid;
        }
    }
    if name == "TimeGenerated" {
        Type::Time
    } else {
        Type::Unknown
    }
}

/// A plan of one row without columns: what a `print` has below it.
pub(super) fn one_row() -> Plan {
    Plan::values(
        vec!["$one".to_owned()],
        vec![vec![Term::constant(Constant::Int(1))]],
    )
}

/// A pattern without the `(?i)` before it.
#[verus_spec(r =>
    ensures
        r matches Some(rest) ==> pattern@ == "(?i)"@ + rest@,
        r is None ==> !(exists|rest: Text| pattern@ == #[trigger] ("(?i)"@ + rest)),
)]
pub(super) fn without_flag(pattern: &str) -> Option<&str> {
    proof! { reveal_strlit("(?i)"); }
    if !begins(pattern, "(?i)") {
        proof! {
            assert forall|rest: Text| pattern@ != #[trigger] ("(?i)"@ + rest) by {
                assert(("(?i)"@ + rest).take(4) =~= "(?i)"@);
            }
        }
        return None;
    }
    proof_decl! {
        let ghost flag = "(?i)"@;
        let ghost tail = pattern@.skip(4);
    }
    proof! {
        assert(pattern@ =~= flag + tail);
        encode_utf8_concat(flag, tail);
        assert(is_ascii_chars(flag));
        is_ascii_chars_encode_utf8(flag);
        assert(encode_utf8(flag).len() == 4);
        encode_utf8_valid_utf8(pattern@);
        encode_utf8_valid_utf8(tail);
        if tail.len() == 0 {
            assert(encode_utf8(tail).len() == 0) by { reveal_with_fuel(encode_utf8, 2); }
            is_char_boundary_start_end_of_seq(pattern.spec_bytes());
        } else {
            is_char_boundary_start_end_of_seq(encode_utf8(tail));
            is_char_boundary_iff_not_is_continuation_byte(encode_utf8(tail), 0);
            assert(encode_utf8(tail).len() > 0) by { reveal_with_fuel(encode_utf8, 2); }
            assert(pattern.spec_bytes()[4] == encode_utf8(tail)[0]);
            is_char_boundary_iff_not_is_continuation_byte(pattern.spec_bytes(), 4);
        }
    }
    let (_, rest) = pattern.split_at(4);
    proof! {
        assert(rest.spec_bytes() =~= encode_utf8(tail));
        encode_utf8_decode_utf8(rest@);
        encode_utf8_decode_utf8(tail);
    }
    Some(rest)
}

#[cfg(test)]
mod tests {
    use super::{is_no_guid, long_part, real_text, whole_part};

    #[test]
    fn a_real_is_written_without_an_exponent_where_kql_writes_none() {
        for (of, written) in [
            (0.0, Some("0.0")),
            (-0.0, Some("-0.0")),
            (0.0001, Some("0.0001")),
            (-1.5, Some("-1.5")),
            (999_999_999_999_999.9, Some("999999999999999.9")),
            (1e15, None),
            (-1e15, None),
            (0.000_099, None),
        ] {
            assert_eq!(real_text(f64::to_bits(of)).as_deref(), written, "{of}");
        }
    }

    #[test]
    fn a_real_is_cut_to_a_whole_number_as_far_as_an_int_goes() {
        for (of, whole) in [
            (-1.9, Some(-1)),
            (2_147_483_647.9, Some(2_147_483_647)),
            (-2_147_483_648.9, Some(-2_147_483_648)),
            (2_147_483_648.0, None),
            (-2_147_483_649.0, None),
        ] {
            assert_eq!(whole_part(f64::to_bits(of)), whole, "{of}");
        }
    }

    #[test]
    fn a_real_is_cut_to_a_long_as_far_as_one_goes() {
        for (of, whole) in [
            (3_000_000_000.5, Some(3_000_000_000)),
            (-1.9, Some(-1)),
            (-9_223_372_036_854_775_808.0, Some(i64::MIN)),
            (9_223_372_036_854_775_808.0, None),
            (f64::NAN, None),
        ] {
            assert_eq!(long_part(f64::to_bits(of)), whole, "{of}");
        }
    }

    #[test]
    fn a_text_is_surely_no_guid_only_where_no_way_of_writing_one_fits() {
        for (text, none) in [
            ("", true),
            ("a", true),
            ("74be27de-1e4e-49d9-b579-fe0b331d364", true),
            ("74be27de1e4e49d9b579fe0b331d3642", false),
            ("urn:uuid:74be27de-1e4e-49d9-b579-fe0b331d3642", false),
            ("{0x1,0x2,0x3,{0x4,0x5,0x6,0x7,0x8,0x9,0xa,0xb}}", true),
        ] {
            assert_eq!(is_no_guid(text), none, "{text}");
        }
    }
}
