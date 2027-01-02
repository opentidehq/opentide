//! Terms made of terms already made: conversions, the rows of the profile, and
//! what a constant or a column says of itself. Nothing here reads the tree.
//!
//! Verus: pending #5243

#[cfg(verus_keep_ghost)]
use crate::kql::printed::{is_one, is_one_row};
use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Kind as Is, Value as Held, cast, read_number as read_held};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::member as member_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use opentide_semantics::words::{Fraction, Kind};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

#[cfg(verus_keep_ghost)]
use super::compared::{beside_of, conv, cut, has_const, real_constant, real_whole, written_real};
use super::literal;
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::suffix_type;
#[cfg(verus_keep_ghost)]
use super::meaning::values::negated;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    as_written, asks, bool_text as written_bool, by_box, by_row, converted as value_converted,
    counted, either, given_as, has_room, mapped, read_constant, real_of, row_for, text_read,
    type_name, whole_text, written_text,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{loose, number_type, whole_type};
#[cfg(verus_keep_ghost)]
use super::member::{is_member, lemma_get_made, lemma_looked, looked};
#[cfg(verus_keep_ghost)]
use super::minus::{has_minus, is_negated, lemma_minus_one, lemma_product_made};
use super::own::is_kept;
#[cfg(verus_keep_ghost)]
use super::own::{constant_in, constant_int, constant_text, is_own, lemma_comes_to_its_own};
#[cfg(verus_keep_ghost)]
use super::rows::{all_given, as_rowed, makes_row, no_constant, row_makes};
use super::rows::{given, made_or, of_row, of_row_or, row_of};
use super::types::Type;
use crate::exabeam::glyphs;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Json, Op, Plan, Predicate, Term, Why, list, under,
};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_json, listed};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
use crate::profile::{Given, Profile};
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    argument_worth, lemma_boxed_worth_any, lemma_constant_worth_any, lemma_plain_worth_any,
    lemma_wider_worth_any, unknown_box,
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

/// The name of a column as it stands in the name that Kusto makes of it, with the `$` that the
/// query writes: of `$$y`, which is the column `$y`, `max_$y`.
#[verus_spec(r =>
    ensures
        r@ == super::meaning::shown(name@),
)]
pub(super) fn shown(name: &str) -> String {
    if !begins(name, "$$") {
        proof! {
            reveal_strlit("$$");
            if name@.len() > 1 && name@[0] == '$' && name@[1] == '$' {
                assert(name@.take(2) =~= "$$"@);
            }
        }
        return name.to_owned();
    }
    proof! {
        reveal_strlit("$$");
        assert(name@.take(2)[0] == '$' && name@.take(2)[1] == '$');
    }
    let mut out = String::new();
    let mut is_first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == name@,
            is_first == (it.index@ == 0),
            out@ == if it.index@ == 0 { Seq::<char>::empty() } else { name@.subrange(1, it.index@ as int) },
    ))]
    for c in name.chars() {
        if !is_first {
            out.push(c);
        }
        is_first = false;
        proof! {
            assert(out@ =~= name@.subrange(1, it.index@ + 1));
        }
    }
    proof! { assert(out@ =~= name@.skip(1)); }
    out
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
#[expect(
    clippy::cast_sign_loss,
    reason = "the number is checked not to be negative"
)]
#[verus_spec(r =>
    ensures
        r@ == whole_text(of as int),
)]
fn written_whole(of: i64) -> String {
    if of < 0 {
        let mut out = String::new();
        out.push('-');
        let digits = decimal_of((-(of + 1)) as u64 + 1);
        out.push_str(&digits);
        proof! {
            reveal_strlit("-");
            assert(out@ =~= whole_text(of as int));
        }
        out
    } else {
        let r = decimal_of(of as u64);
        proof! { assert(r@ =~= whole_text(of as int)); }
        r
    }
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
// unproved(pending #5243): nothing is said of a `real` that the query writes.
// Trusted: claims nothing.
#[verus_verify(external_body)]
fn negated_bits(bits: u64) -> f64 {
    -f64::from_bits(bits)
}

verus! {

/// A constant that a term writes with no type beside it is read as the value
/// of what it holds.
proof fn lemma_plain_constant(term: Term, v: formal::Json)
    requires
        is_own(term.formal()),
        get(term.formal(), "const"@) == Some(v),
        !(get(term.formal(), "type"@) matches Some(formal::Json::Str(_))),
    ensures
        constant_in(term) == Some(formal::value_of(v)),
{
    reveal(form::constant);
    let j = term.formal();
    assert(form::constant(j) is Some);
    match get(j, "type"@) {
        None => {},
        Some(k) => {
            assert(!(k is Str));
            assert(form::constant(j) is None);
        },
    }
}

/// A term that writes a null with a type beside it is no constant that can
/// be read, so one that is read has none.
proof fn lemma_null_constant(term: Term)
    requires
        is_own(term.formal()),
        get(term.formal(), "const"@) == Some(formal::Json::Null),
    ensures
        constant_in(term) == Some(Value::Missing),
{
    reveal(form::constant);
    let j = term.formal();
    assert(form::constant(j) is Some);
    match get(j, "type"@) {
        None => {},
        Some(k) => {
            assert(form::constant(j) is None);
        },
    }
}

/// A term that writes a double is read as one.
proof fn lemma_real_constant(term: Term, bits: u64)
    requires
        is_own(term.formal()),
        get(term.formal(), "const"@) == Some(formal::Json::Real(bits)),
    ensures
        constant_in(term) matches Some(Value::Real(_)),
{
    reveal(form::constant);
    let j = term.formal();
    assert(form::constant(j) is Some);
}

/// What a conversion makes of the outcomes is at least what it started from,
/// and what the constant reads as.
proof fn lemma_written_wider(outcomes: Comes, from: Type, to: Type, c: Option<Value>)
    ensures
        forall|f: Fate<Value>| outcomes(f) ==> #[trigger] as_written(outcomes, from, to, c)(f),
{
    match c {
        Some(v) => {
            match read_constant(from, to, v) {
                Some(_) => {},
                None => {},
            }
        },
        None => {},
    }
}

/// A value that stays as it is, as what its conversion comes to.
proof fn lemma_stays(q: Asked, w: World, at: Scope, term: Term, may: Comes, from: Type, to: Type)
    requires
        worth_any(w, term, at, may),
        from == to || loose(to) || (whole_type(from) && (to == Type::Long || to == Type::Real)),
    ensures
        worth_any(
            w,
            term,
            at,
            as_written(value_converted(q, may, from, to), from, to, constant_in(term)),
        ),
{
    let converted = value_converted(q, may, from, to);
    let target = as_written(converted, from, to, constant_in(term));
    lemma_written_wider(converted, from, to, constant_in(term));
    assert forall|f: Fate<Value>| #[trigger] may(f) implies target(f) by {
        assert(converted(f));
    }
    lemma_wider_worth_any(w, term, at, may, target);
}

/// A constant that is written for what a conversion reads of a constant is that.
proof fn lemma_folded(
    q: Asked,
    w: World,
    at: Scope,
    term: Term,
    may: Comes,
    from: Type,
    to: Type,
    made: Constant,
    r: Term,
)
    requires
        constant_in(term) matches Some(v) && read_constant(from, to, v) == value_in(made),
        value_in(made) is Some,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Const(v)
                && crate::made::constant_says(made.says(), v)),
    ensures
        worth_any(
            w,
            r,
            at,
            as_written(value_converted(q, may, from, to), from, to, constant_in(term)),
        ),
{
    lemma_constant_worth_any(w, made, r, at);
    let x = value_in(made)->0;
    let target = as_written(value_converted(q, may, from, to), from, to, constant_in(term));
    assert forall|f: Fate<Value>| #[trigger] just(x)(f) implies target(f) by {}
    lemma_wider_worth_any(w, r, at, just(x), target);
}

/// A whole constant that is written as the real it is.
proof fn lemma_widened(
    q: Asked,
    w: World,
    at: Scope,
    term: Term,
    may: Comes,
    from: Type,
    n: int,
    bits: u64,
    r: Term,
)
    requires
        worth_any(w, term, at, may),
        is_own(term.formal()),
        whole_type(from),
        constant_in(term) == Some(Value::Int(n)),
        Value::Real(bits) == real_of(Value::Int(n)),
        worth_any(w, r, at, just(Value::Real(bits))),
    ensures
        worth_any(
            w,
            r,
            at,
            as_written(
                value_converted(q, may, from, Type::Real),
                from,
                Type::Real,
                constant_in(term),
            ),
        ),
{
    let converted = value_converted(q, may, from, Type::Real);
    let target = as_written(converted, from, Type::Real, constant_in(term));
    assert(get(term.formal(), "const"@) is Some);
    lemma_comes_to_its_own(w, term, at, may);
    assert(may(Ok::<Value, _>(Value::Int(n))));
    lemma_written_wider(converted, from, Type::Real, constant_in(term));
    assert(converted(Ok::<Value, _>(Value::Real(bits))));
    assert forall|f: Fate<Value>| #[trigger] just(Value::Real(bits))(f) implies target(f) by {}
    lemma_wider_worth_any(w, r, at, just(Value::Real(bits)), target);
}

} // verus!

/// A constant term, with no type beside it, and what it holds.
#[verus_spec(r =>
    requires
        is_own(term.formal()),
    ensures
        r matches Some(v) ==> get(term.formal(), "const"@) == Some(json(*v))
            && constant_in(*term) == Some(formal::value_of(json(*v))),
)]
fn plain_constant(term: &Term) -> Option<&Json> {
    match term.as_constant() {
        Some((value, None)) => {
            proof! { lemma_plain_constant(*term, json(*value)); }
            Some(value)
        }
        _ => None,
    }
}

/// A list of one argument, a term.
#[verus_spec(r =>
    ensures
        r@.len() == 1,
        r@[0].term == term,
        r@[0].test is None,
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn one_given(term: Term) -> Vec<Given> {
    let mut all = Vec::new();
    all.push(given(term));
    all
}

/// A value as another type, as the profile's row of the pair says.
#[expect(
    clippy::collapsible_if,
    clippy::manual_range_contains,
    clippy::too_many_lines,
    reason = "Verus reads neither let chains nor ranges, and the proof stands beside each return"
)]
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        plainly(r.formal()),
        from == to ==> r == term,
        no_constant(term.formal()) ==> no_constant(r.formal()),
        from == to || (from == Type::Int && to == Type::Long) ==> r == term,
        to == Type::Dyn ==> r == term,
        forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, term, at, may)
                ==> worth_any(w, r, at, as_written(value_converted(q, may, from, to), from, to, constant_in(term))),
)]
pub(super) fn converted(profile: &Profile, term: Term, from: Type, to: Type) -> Term {
    proof_decl! { let ghost original = term; }
    if from.is(to) || to.is(Type::Unknown) || to.is(Type::Dyn) {
        proof! {
            assert forall|q: Asked, w: World, at: Scope, may: Comes|
                q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                    implies worth_any(w, term, at, as_written(value_converted(q, may, from, to), from, to, constant_in(original))) by {
                lemma_stays(q, w, at, term, may, from, to);
            }
        }
        return term;
    }
    let kept = is_kept(&term);
    let constant = term.as_constant().is_some();
    // A real that is a constant is written as one, `5.0`: its text says so. A
    // real does not hold every larger whole number, which stays as it is.
    if kept && from.is_whole() && to.is(Type::Real) {
        if let Some(value) = plain_constant(&term) {
            if let Is::Int(whole) = &value.kind {
                let whole = *whole;
                if -9_007_199_254_740_992 <= whole && whole <= 9_007_199_254_740_992 {
                    if let Some(bits) = real_from(whole) {
                        let made = Constant::Real(bits);
                        proof_decl! { let ghost written = made; }
                        let r = Term::constant(made);
                        proof! {
                            let n = whole as int;
                            assert(constant_in(original) == Some(Value::Int(n)));
                            assert forall|q: Asked, w: World, at: Scope, may: Comes|
                                q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                                    implies worth_any(w, r, at, as_written(value_converted(q, may, from, to), from, to, constant_in(original))) by {
                                lemma_constant_worth_any(w, written, r, at);
                                lemma_widened(q, w, at, original, may, from, n, bits.to_bits_spec(), r);
                            }
                        }
                        return r;
                    }
                }
            }
        }
    }
    // A module's number is whole or not by itself.
    if from.is_whole() && (to.is(Type::Long) || to.is(Type::Real)) {
        proof! {
            assert forall|q: Asked, w: World, at: Scope, may: Comes|
                q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                    implies worth_any(w, term, at, as_written(value_converted(q, may, from, to), from, to, constant_in(original))) by {
                lemma_stays(q, w, at, term, may, from, to);
            }
        }
        return term;
    }
    if kept {
        if let Some(made) = constant_as(&term, from, to) {
            proof_decl! { let ghost written = made; }
            let r = Term::constant(made);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, may: Comes|
                    q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                        implies worth_any(w, r, at, as_written(value_converted(q, may, from, to), from, to, constant_in(original))) by {
                    lemma_folded(q, w, at, original, may, from, to, written, r);
                }
            }
            return r;
        }
    }
    let named = if from.is_loose() { Type::Dyn } else { from };
    let name = joined_name(named.name(), to.name());
    proof! { assert(name@ == pair_name(from, to)); }
    if from.is_whole() && (to.is(Type::Time) || to.is(Type::Span)) {
        // A number of ticks has no row: the box of the pair's name.
        let given = one_given(term);
        proof_decl! { let ghost all = given@; }
        let r = of_row_or(None, &name, given, Why::Unsupported, constant);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, may: Comes|
                q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                    implies worth_any(w, r, at, as_written(value_converted(q, may, from, to), from, to, constant_in(original))) by {
                lemma_by_box(q, w, at, original, may, from, to, r, all, name@);
            }
        }
        return r;
    }
    // An `int` goes by the `long`'s row where it has none of its own.
    let mut name = name;
    proof_decl! { let ghost mut switched = false; }
    if from.is(Type::Int) {
        let long = joined_name(Type::Long.name(), to.name());
        proof! { assert(long@ == long_name(to)); }
        let own_none = row_of(profile, "conversion", &name, 1).is_none();
        let long_some = row_of(profile, "conversion", &long, 1).is_some();
        if own_none && long_some {
            name = long;
            proof! { switched = true; }
        }
        proof! {
            assert(own_none == (row_for(profile.says().rows, "conversion"@, pair_name(from, to), 1) is None));
            assert(long_some == (row_for(profile.says().rows, "conversion"@, long_name(to), 1) is Some));
        }
    }
    let given = one_given(term);
    proof_decl! { let ghost all = given@; }
    let r = made_or(profile, "conversion", &name, given, constant);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                implies worth_any(w, r, at, as_written(value_converted(q, may, from, to), from, to, constant_in(original))) by {
            lemma_one_given(w, at, all, original, may);
            assert(all_given(w, at, all, seq![may]));
            lemma_by_row(q, w, at, original, may, from, to, r, all, name@, switched);
        }
    }
    r
}

verus! {

/// The name of a pair of types in the rows that convert values.
spec fn pair_name(from: Type, to: Type) -> Text {
    type_name(from) + "::"@ + type_name(to)
}

/// The name of the pair of a `long` and a type.
spec fn long_name(to: Type) -> Text {
    type_name(Type::Long) + "::"@ + type_name(to)
}

/// A conversion that is written as the row of a name comes to what the pair's
/// conversion does, where it is not one that stays or counts ticks.
proof fn lemma_row_wider(q: Asked, may: Comes, from: Type, to: Type, name: Text, switched: bool)
    requires
        !(from == to || loose(to) || (whole_type(from) && (to == Type::Long || to == Type::Real))),
        !(whole_type(from) && (to == Type::Time || to == Type::Span)),
        name == if switched {
            long_name(to)
        } else {
            pair_name(from, to)
        },
        switched ==> from == Type::Int && row_for(
            q.rows,
            "conversion"@,
            pair_name(from, to),
            1,
        ) is None && row_for(q.rows, "conversion"@, long_name(to), 1) is Some,
        !switched && from == Type::Int ==> !(row_for(
            q.rows,
            "conversion"@,
            pair_name(from, to),
            1,
        ) is None && row_for(q.rows, "conversion"@, long_name(to), 1) is Some),
    ensures
        forall|f: Fate<Value>| #[trigger]
            by_row(q, "conversion"@, name, seq![may])(f) ==> value_converted(q, may, from, to)(f),
{
    assert forall|f: Fate<Value>| #[trigger]
        by_row(q, "conversion"@, name, seq![may])(f) implies value_converted(q, may, from, to)(
        f,
    ) by {
        if switched {
            assert(name == long_name(to));
        } else {
            assert(name == pair_name(from, to));
        }
    }
}

/// The same for a pair of a whole number and a time or a timespan, which has
/// no row and is a box.
proof fn lemma_boxed_wider(q: Asked, may: Comes, from: Type, to: Type, name: Text)
    requires
        whole_type(from) && (to == Type::Time || to == Type::Span),
        name == pair_name(from, to),
    ensures
        forall|f: Fate<Value>| #[trigger]
            by_box(q, name, seq![may])(f) ==> value_converted(q, may, from, to)(f),
{
}

/// A list of one argument that is a term, and what it comes to.
proof fn lemma_one_given(w: World, at: Scope, all: Seq<Given>, term: Term, may: Comes)
    requires
        all.len() == 1,
        all[0].term == term,
        all[0].test is None,
        worth_any(w, term, at, may),
    ensures
        all_given(w, at, all, seq![may]),
{
    assert forall|i: int| 0 <= i < 1 implies given_as(w, at, #[trigger] all[i], seq![may][i]) by {
        assert(i == 0);
    }
}

/// A conversion that is the box of the pair's name.
proof fn lemma_by_box(
    q: Asked,
    w: World,
    at: Scope,
    term: Term,
    may: Comes,
    from: Type,
    to: Type,
    r: Term,
    all: Seq<Given>,
    name: Text,
)
    requires
        asks(q, w, at),
        worth_any(w, term, at, may),
        all.len() == 1,
        all[0].term == term,
        all[0].test is None,
        makes_row(r, None, name, all),
        whole_type(from) && (to == Type::Time || to == Type::Span),
        name == pair_name(from, to),
    ensures
        worth_any(
            w,
            r,
            at,
            as_written(value_converted(q, may, from, to), from, to, constant_in(term)),
        ),
{
    lemma_one_given(w, at, all, term, may);
    let args = seq![may];
    assert(all_given(w, at, all, args));
    assert(worth_any(w, r, at, row_makes(q, as_rowed(None), name, args)));
    assert(row_makes(q, None, name, args) == by_box(q, name, args));
    lemma_boxed_wider(q, may, from, to, name);
    let converted = value_converted(q, may, from, to);
    let target = as_written(converted, from, to, constant_in(term));
    lemma_written_wider(converted, from, to, constant_in(term));
    lemma_wider_worth_any(w, r, at, by_box(q, name, args), target);
}

/// A conversion that is the row of a pair's name, or the box of it.
proof fn lemma_by_row(
    q: Asked,
    w: World,
    at: Scope,
    term: Term,
    may: Comes,
    from: Type,
    to: Type,
    r: Term,
    all: Seq<Given>,
    name: Text,
    switched: bool,
)
    requires
        asks(q, w, at),
        worth_any(w, term, at, may),
        all.len() == 1,
        all[0].term == term,
        all[0].test is None,
        worth_any(w, r, at, by_row(q, "conversion"@, name, seq![may])),
        !(from == to || loose(to) || (whole_type(from) && (to == Type::Long || to == Type::Real))),
        !(whole_type(from) && (to == Type::Time || to == Type::Span)),
        name == if switched {
            long_name(to)
        } else {
            pair_name(from, to)
        },
        switched ==> from == Type::Int && row_for(
            q.rows,
            "conversion"@,
            pair_name(from, to),
            1,
        ) is None && row_for(q.rows, "conversion"@, long_name(to), 1) is Some,
        !switched && from == Type::Int ==> !(row_for(
            q.rows,
            "conversion"@,
            pair_name(from, to),
            1,
        ) is None && row_for(q.rows, "conversion"@, long_name(to), 1) is Some),
    ensures
        worth_any(
            w,
            r,
            at,
            as_written(value_converted(q, may, from, to), from, to, constant_in(term)),
        ),
{
    lemma_row_wider(q, may, from, to, name, switched);
    let converted = value_converted(q, may, from, to);
    let target = as_written(converted, from, to, constant_in(term));
    lemma_written_wider(converted, from, to, constant_in(term));
    lemma_wider_worth_any(w, r, at, by_row(q, "conversion"@, name, seq![may]), target);
}

} // verus!

/// The whole number that a text writes, in the meaning's words.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> read_number(text@) == Some(Value::Int(n as int)),
)]
fn whole_read(text: &str) -> Option<i64> {
    match read_held(text) {
        Some(Held::Int(n)) => Some(n),
        _ => None,
    }
}

/// Whether a text has fewer than 32 characters, of which Kusto reads no guid.
#[verus_spec(r =>
    ensures
        r == (text@.len() < 32),
)]
fn is_short(text: &str) -> bool {
    glyphs::characters(text).len() < 32
}

/// The `bool` that a text writes as `true` or `false`, in any letter case.
#[verus_spec(r =>
    ensures
        match r {
            Some(b) => fold(FoldCase::Ascii, text@) == if b {
                "true"@
            } else {
                "false"@
            },
            None => true,
        },
)]
fn bool_of(text: &str) -> Option<bool> {
    let lower = lowercased(text);
    proof! {
        reveal_strlit("true");
        reveal_strlit("false");
    }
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
#[verus_spec(r =>
    ensures
        r@ == if dynamic {
            if of {
                "true"@
            } else {
                "false"@
            }
        } else {
            written_bool(of)
        },
)]
fn bool_written(of: bool, dynamic: bool) -> String {
    proof! {
        reveal_strlit("true");
        reveal_strlit("false");
        reveal_strlit("True");
        reveal_strlit("False");
    }
    let text = match (of, dynamic) {
        (true, false) => "True",
        (false, false) => "False",
        (true, true) => "true",
        (false, true) => "false",
    };
    text.to_owned()
}

/// A constant text as a constant of another type, where that can be told here.
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> {
            &&& to != Type::Str
            &&& !loose(to)
            &&& value_in(c) is Some
            &&& written_text(to, text@) == value_in(c)
            &&& has_room(to, value_in(c)->0)
        },
)]
#[expect(
    clippy::manual_range_contains,
    clippy::manual_map,
    reason = "Verus reads neither ranges nor `Option::map` with a closure"
)]
fn text_as(text: &str, to: Type) -> Option<Constant> {
    if to.is(Type::Time) {
        read_time(text)
    } else if to.is(Type::Span) {
        read_span(text)
    } else if to.is(Type::Int) {
        match whole_read(text) {
            Some(n) if -0x8000_0000 <= n && n <= 0x7fff_ffff => Some(Constant::Int(n)),
            _ => None,
        }
    } else if to.is(Type::Long) {
        match whole_read(text) {
            Some(n) => Some(Constant::Int(n)),
            None => None,
        }
    } else if to.is(Type::Bool) {
        match bool_of(text) {
            Some(b) => Some(Constant::Bool(b)),
            None => None,
        }
    } else if to.is(Type::Guid) {
        if is_short(text) {
            Some(Constant::Missing)
        } else {
            read_guid(text)
        }
    } else {
        None
    }
}

/// A constant as a constant of another type, where that can be told here: what
/// the meaning reads of it.
#[verus_spec(r =>
    requires
        is_own(term.formal()),
        !loose(to),
    ensures
        r matches Some(c) ==> {
            &&& constant_in(*term) matches Some(v) && read_constant(from, to, v) == value_in(c)
            &&& value_in(c) is Some
        },
)]
fn constant_as(term: &Term, from: Type, to: Type) -> Option<Constant> {
    let value = plain_constant(term)?;
    let text_from = from.is(Type::Str) || from.is(Type::Dyn);
    let dynamic = from.is(Type::Dyn);
    match &value.kind {
        Is::Null => {
            if to.is(Type::Str) {
                Some(Constant::Text(String::new()))
            } else {
                Some(Constant::Missing)
            }
        }
        Is::Str(text) => {
            if text_from {
                text_as(text, to)
            } else {
                None
            }
        }
        Is::Int(n) => {
            if to.is(Type::Str) && (from.is_whole() || dynamic) {
                Some(Constant::Text(written_whole(*n)))
            } else {
                None
            }
        }
        Is::Bool(b) => {
            if to.is(Type::Str) && (from.is(Type::Bool) || dynamic) {
                Some(Constant::Text(bool_written(*b, dynamic)))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The time that a text writes, as the meaning's reader of KQL's texts says.
// unproved(vendor): which texts Kusto reads as a `datetime` is its own.
// Trusted: its answer is what `text_read` names.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> value_in(c) is Some && text_read(Type::Time, text@) == value_in(c),
)]
fn read_time(text: &str) -> Option<Constant> {
    Some(Constant::Time(literal::datetime(text)?))
}

/// The same for a `timespan`.
// unproved(vendor): which texts Kusto reads as a `timespan` is its own.
// Trusted: its answer is what `text_read` names.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> value_in(c) is Some && text_read(Type::Span, text@) == value_in(c),
)]
fn read_span(text: &str) -> Option<Constant> {
    Some(Constant::Duration(literal::timespan(text)?))
}

/// The same for a `guid`, of 32 characters or more.
// unproved(vendor): which texts Kusto reads as a `guid` is its own.
// Trusted: its answer is what `text_read` names.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> value_in(c) is Some && text_read(Type::Guid, text@) == value_in(c),
)]
fn read_guid(text: &str) -> Option<Constant> {
    is_guid(text).then(|| Constant::Text(lowercased(text)))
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
#[expect(clippy::collapsible_if, reason = "Verus reads no let chains")]
pub(super) fn one_as(profile: &Profile, term: Term, from: Type, to: Type) -> Term {
    proof_decl! { let ghost original = term; }
    // A whole constant typed as a real, `toreal(5)`, is written as one: `5.0`.
    let mut term = term;
    proof_decl! { let ghost mut replaced = false; }
    if from.is(Type::Real) && to.is(Type::Str) {
        if let Some(whole) = whole_of(&term) {
            if let Some(nearest) = real_from(whole) {
                term = Term::constant(Constant::Real(nearest));
                proof! { replaced = true; }
            }
        }
    }
    proof! {
        if replaced {
            assert(has_const(original));
        } else {
            assert(term == original);
        }
    }
    let is_real = from.is(Type::Real) && to.is(Type::Str) && term.as_constant().is_some();
    proof! {
        if is_real && !replaced {
            assert(has_const(original));
        }
        if is_real || replaced {
            assert(from == Type::Real && has_const(original));
        }
    }
    let kept = is_kept(&term);
    if kept || !to.is(Type::Str) {
        if let Some(made) = cast_constant(&term, to) {
            proof_decl! { let ghost written = made; }
            let r = Term::constant(made);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, may: Comes|
                    q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                        && to == Type::Str && !real_constant(original, from)
                        implies worth_any(w, r, at, conv(q, may, from, to, constant_in(original))) by {
                    assert(!replaced);
                    lemma_cast_text(q, w, at, original, may, from, written, r);
                }
            }
            return r;
        }
    }
    // Kusto writes an exponent where the row of the pair does not.
    if is_real {
        let r = of_row(None, "tostring", one_given(term), Why::Unsupported);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, may: Comes|
                q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                    && to == Type::Str && !real_constant(original, from)
                    implies worth_any(w, r, at, conv(q, may, from, to, constant_in(original))) by {
                assert(real_constant(original, from));
            }
        }
        return r;
    }
    if from.is(Type::Real) && to.is(Type::Bool) {
        let whole = converted(profile, term, from, Type::Long);
        return converted(profile, whole, Type::Long, to);
    }
    let r = converted(profile, term, from, to);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, original, at, may)
                && to == Type::Str && !real_constant(original, from)
                implies worth_any(w, r, at, conv(q, may, from, to, constant_in(original))) by {
            assert(!replaced);
        }
    }
    r
}

verus! {

/// A constant that a null or a `string` text makes of a term, and what it comes to.
proof fn lemma_cast_text(
    q: Asked,
    w: World,
    at: Scope,
    term: Term,
    may: Comes,
    from: Type,
    made: Constant,
    r: Term,
)
    requires
        asks(q, w, at),
        worth_any(w, term, at, may),
        is_own(term.formal()),
        !real_constant(term, from),
        (get(term.formal(), "const"@) == Some(formal::Json::Null) && value_in(made) == Some(
            Value::Str(Seq::empty()),
        )) || get(term.formal(), "const"@) matches Some(formal::Json::Real(_)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Const(v)
                && crate::made::constant_says(made.says(), v)),
    ensures
        worth_any(w, r, at, conv(q, may, from, Type::Str, constant_in(term))),
{
    match get(term.formal(), "const"@) {
        Some(formal::Json::Real(bits)) => {
            lemma_real_constant(term, bits);
            assert(real_constant(term, from));
        },
        _ => {
            lemma_null_constant(term);
            assert(constant_in(term) == Some(Value::Missing));
            assert(read_constant(from, Type::Str, Value::Missing) == Some(
                Value::Str(Seq::empty()),
            ));
            lemma_folded(q, w, at, term, may, from, Type::Str, made, r);
        },
    }
}

} // verus!

/// The constant that a number or a `bool` is as another type, where the row of
/// the pair would write an expression.
#[verus_spec(r =>
    ensures
        to == Type::Long && written_real(*of) && real_whole(constant_in(*of)) ==> (r matches Some(c)
            && value_in(c) == Some(cut(constant_in(*of)->0))),
        to == Type::Str ==> (r matches Some(c) ==> (get(of.formal(), "const"@) == Some(formal::Json::Null)
            && value_in(c) == Some(Value::Str(Seq::empty())))
            || get(of.formal(), "const"@) matches Some(formal::Json::Real(_))),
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

/// A whole number as the real that the meaning's cast gives it, `None` where it gives none.
#[verus_spec(r =>
    ensures
        r matches Some(x) ==> Value::Real(x.to_bits_spec()) == real_of(Value::Int(whole as int)),
)]
fn real_from(whole: i64) -> Option<f64> {
    match cast(&Held::Int(whole), Kind::Real, None, Fraction::Cut) {
        Held::Real(bits) => Some(double(bits)),
        _ => None,
    }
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

/// `-x`. What it gives is said of a number and of a span, where the query does not write it.
// unproved(pending #5243): of a number that the query writes, nothing is said yet.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        plainly(r.0.formal()),
        is_negated(term, ty, r),
)]
pub(super) fn negative(profile: &Profile, term: Term, ty: Type) -> (Term, Type) {
    proof_decl! { let ghost (given, of) = (term, ty); }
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
    proof_decl! { let ghost (x, one) = (term, minus_one); }
    let r = Term::call("multiply", vec![term, minus_one]);
    proof! {
        if has_minus(of) {
            assert(x == given);
            assert forall|w: World, at: Scope, a: Comes| #[trigger] worth_any(w, given, at, a) implies worth_any(w, r, at, negated(a, of)) && no_constant(r.formal()) by {
                lemma_constant_worth_any(w, Constant::Int((-1) as i64), one, at);
                lemma_minus_one(w, r, x, one, at, a, of);
            }
            lemma_product_made(r, seq![x, one]);
        }
    }
    (r, ty)
}

/// A constant number with the other sign, where there is one.
#[verus_spec(r =>
    ensures
        r is Some ==> get(term.formal(), "const"@) is Some,
)]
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
        constant_in(*term) matches Some(Value::List(of)) ==> ((forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Str)
            ==> r is Some) && (r matches Some(all) ==> all@.len() == of.len()
            && forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] == Value::Str(all@[i]@)),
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
            proof_decl! {
                let ghost read = match constant_in(*term) {
                    Some(Value::List(of)) => of,
                    _ => Seq::empty(),
                };
            }
            let mut texts: Vec<&str> = Vec::with_capacity(all.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    !(constant_in(*term) matches Some(Value::Str(_))),
                    constant_in(*term) matches Some(Value::List(of)) ==> of == read && read.len() == all@.len(),
                    forall|k: int| 0 <= k < read.len() ==> #[trigger] read[k] == formal::value_of(json(all@[k])),
                    texts@.len() == i,
                    forall|k: int| 0 <= k < i && k < read.len() ==> #[trigger] read[k] == Value::Str(texts@[k]@),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                proof! {
                    crate::made::lemma_json(all@[i as int]);
                    if i < read.len() {
                        assert(read[i as int] == formal::value_of(json(all@[i as int])));
                    }
                }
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
#[verus_spec(r =>
    ensures
        get(term.formal(), "const"@) is Some ==> r,
)]
pub(super) fn is_plain_value(term: &Term) -> bool {
    under(term.draft(), "field").is_some()
        || under(term.draft(), "held").is_some()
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
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        is_member(of, name, r),
)]
pub(super) fn member(of: Term, name: Term) -> Term {
    let alone = vec![of];
    proof! { assert(alone@ =~= seq![of]); }
    let least = Term::call("least", alone);
    let r = Term::call("get", vec![least, name]);
    proof! {
        lemma_get_made(r, seq![least, name]);
        assert forall|w: World, at: Scope, a: Comes, s: Text| #![trigger worth_any(w, of, at, a), just(Value::Str(s))] worth_any(w, of, at, a) && worth_any(w, name, at, just(Value::Str(s))) implies worth_any(w, r, at, looked(a, s)) by {
            lemma_looked(w, of, least, name, r, at, a, s);
        }
    }
    r
}

// unproved(pending #5243)
/// A column as the values of a list: converted where its type is another than
/// the tested value's. A null stays none, also as a text.
#[verus_verify(external_body)]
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
// unproved(pending #5243): a member of another type
#[verus_verify(external_body)]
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

verus! {

/// The functions whose call gives a list as it is.
pub(super) open spec fn keeps_lists(name: Text) -> bool {
    name == "get"@ || name == "split"@ || name == "parse_json"@ || name == "list"@ || name
        == "slice"@ || name == "capture"@
}

/// Whether a draft is a call of this function.
pub(super) open spec fn is_call_of(of: formal::Json, name: Text) -> bool {
    get(of, "call"@) matches Some(formal::Json::Str(called)) && called == name
}

/// The drafts that [`is_exact`] says yes to.
pub(super) open spec fn exact(of: formal::Json) -> bool
    decreases of,
    via exact_ends
{
    match get(of, "choose"@) {
        Some(cases) => cases is List && (forall|i: int|
            0 <= i < cases->List_0.len() ==> (#[trigger] cases->List_0[i]) is List
                && cases->List_0[i]->List_0.len() > 0 && exact(cases->List_0[i]->List_0.last()))
            && match get(of, "else"@) {
            Some(other) => exact(other),
            None => true,
        },
        None => match get(of, "call"@) {
            None => get(of, "held"@) is Some || get(of, "const"@) is Some || get(
                of,
                "box"@,
            ) is Some,
            Some(formal::Json::Str(name)) => keeps_lists(name) || (name == "coalesce"@ && match get(
                of,
                "args"@,
            ) {
                Some(formal::Json::List(args)) => (args.len() > 0 && is_call_of(
                    args[0],
                    "parse_json"@,
                )) || forall|i: int| 0 <= i < args.len() ==> exact(#[trigger] args[i]),
                _ => true,
            }),
            Some(_) => false,
        },
    }
}

#[via_fn]
proof fn exact_ends(of: formal::Json) {
    lemma_part_below(of, "else"@);
    lemma_part_below(of, "choose"@);
    lemma_part_below(of, "args"@);
    if let Some(formal::Json::List(cases)) = get(of, "choose"@) {
        assert forall|i: int|
            0 <= i < cases.len() && (#[trigger] cases[i]) is List && cases[i]->List_0.len()
                > 0 implies is_smaller_than(cases[i]->List_0.last(), of) by {
            let case = cases[i]->List_0;
            assert(is_smaller_than(cases[i], cases));
            assert(is_smaller_than(case[case.len() - 1], case));
        }
    }
    if let Some(formal::Json::List(args)) = get(of, "args"@) {
        assert forall|i: int| 0 <= i < args.len() implies is_smaller_than(
            #[trigger] args[i],
            of,
        ) by {
            assert(is_smaller_than(args[i], args));
        }
    }
}

/// What an object has under a name is a part of it.
proof fn lemma_part_below(of: formal::Json, name: Text)
    ensures
        get(of, name) matches Some(part) ==> is_smaller_than(part, of),
{
    if let formal::Json::Object(members) = of {
        lemma_member_below(members, name);
        if let Some(part) = get(of, name) {
            let i = choose|i: int| 0 <= i < members.len() && (#[trigger] members[i]).1 == part;
            assert(is_smaller_than(members, of));
            assert(is_smaller_than(members[i], members));
            assert(is_smaller_than(members[i].1, members[i]));
        }
    }
}

/// What is found under a name is one of the members.
proof fn lemma_member_below(of: Seq<(Text, formal::Json)>, name: Text)
    ensures
        member_of(of, name) matches Some(part) ==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).1 == part,
    decreases of.len(),
{
    if of.len() > 0 {
        if of.last().0 == name {
            assert(of[of.len() - 1] == of.last());
        } else {
            lemma_member_below(of.drop_last(), name);
            if let Some(part) = member_of(of, name) {
                let i = choose|i: int|
                    0 <= i < of.drop_last().len() && (#[trigger] of.drop_last()[i]).1 == part;
                assert(of[i] == of.drop_last()[i]);
            }
        }
    }
}

} // verus!

/// Whether a list of one is told from its element: what makes a list or takes a
/// part of a value gives it as it is, and so does a column read as it stands
/// ([`Term::held`]); a column read as a field does not.
#[verus_spec(r =>
    ensures
        r == exact(json(*of)),
    decreases json(*of), 1int,
)]
pub(super) fn is_exact(of: &Json) -> bool {
    if let Some(cases) = under(of, "choose") {
        proof! { lemma_part_below(json(*of), "choose"@); }
        return cases_are_exact(cases) && else_is_exact(of);
    }
    let Some(name) = under(of, "call") else {
        return under(of, "held").is_some()
            || under(of, "const").is_some()
            || under(of, "box").is_some();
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
    let Is::List(all) = &args.kind else {
        return true;
    };
    proof_decl! { let ghost parts = listed(all@)->List_0; }
    proof! {
        lemma_json(*args);
        lemma_part_below(json(*of), "args"@);
        assert(json(*args) == formal::Json::List(parts));
        assert forall|i: int| 0 <= i < all@.len() implies #[trigger] parts[i] == json(all@[i]) by {}
    }
    // A text read as JSON, and itself where it is none: that is no list.
    let read = !all.is_empty() && calls(&all[0], "parse_json");
    let each = all_exact(all);
    proof! {
        if each {
            assert forall|i: int| 0 <= i < parts.len() implies exact(#[trigger] parts[i]) by {
                assert(exact(json(all@[i])));
            }
        } else {
            let i = choose|i: int| 0 <= i < all@.len() && !exact(json(#[trigger] all@[i]));
            assert(!exact(parts[i]));
        }
    }
    read || each
}

/// Whether a call of this function gives a list as it is.
#[verus_spec(r =>
    ensures
        r == keeps_lists(name@),
)]
fn gives_as_it_is(name: &str) -> bool {
    name == "get"
        || name == "split"
        || name == "parse_json"
        || name == "list"
        || name == "slice"
        || name == "capture"
}

/// Whether what each case of a `choose` gives is exact.
#[verus_spec(r =>
    ensures
        r == (json(*cases) is List && forall|i: int|
            0 <= i < json(*cases)->List_0.len() ==> (#[trigger] json(*cases)->List_0[i]) is List
                && json(*cases)->List_0[i]->List_0.len() > 0 && exact(
                json(*cases)->List_0[i]->List_0.last(),
            )),
    decreases json(*cases), 0int,
)]
fn cases_are_exact(cases: &Json) -> bool {
    proof! { lemma_json(*cases); }
    let Is::List(all) = &cases.kind else {
        return false;
    };
    proof_decl! { let ghost parts = json(*cases)->List_0; }
    proof! {
        assert(parts.len() == all@.len());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            parts == json(*cases)->List_0,
            json(*cases) == listed(all@),
            parts.len() == all@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] parts[k]) is List && parts[k]->List_0.len()
                > 0 && exact(parts[k]->List_0.last()),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof! {
            assert(parts[i as int] == json(all@[i as int]));
            lemma_json(all@[i as int]);
        }
        let Is::List(case) = &all[i].kind else {
            proof! { assert(!(parts[i as int] is List)); }
            return false;
        };
        if case.is_empty() {
            proof! { assert(parts[i as int]->List_0.len() == 0); }
            return false;
        }
        proof! {
            assert(parts[i as int]->List_0.last() == json(case@[case@.len() - 1]));
            assert(is_smaller_than(parts, json(*cases)));
            assert(is_smaller_than(parts[i as int], parts));
            assert(is_smaller_than(parts[i as int]->List_0, parts[i as int]));
            assert(is_smaller_than(parts[i as int]->List_0.last(), parts[i as int]->List_0));
        }
        if !is_exact(&case[case.len() - 1]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether what a `choose` gives where no case holds is exact.
#[verus_spec(r =>
    ensures
        r == (get(json(*of), "else"@) matches Some(other) ==> exact(other)),
    decreases json(*of), 0int,
)]
fn else_is_exact(of: &Json) -> bool {
    match under(of, "else") {
        Some(other) => {
            proof! { lemma_part_below(json(*of), "else"@); }
            is_exact(other)
        }
        None => true,
    }
}

/// Whether each of these is exact.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < all@.len() ==> exact(json(#[trigger] all@[i])),
    decreases listed(all@), 0int,
)]
fn all_exact(all: &[Json]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> exact(json(#[trigger] all@[k])),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof! {
            let parts = listed(all@)->List_0;
            assert(parts[i as int] == json(all@[i as int]));
            assert(is_smaller_than(parts, listed(all@)));
            assert(is_smaller_than(parts[i as int], parts));
        }
        if !is_exact(&all[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a draft is a call of this function.
#[verus_spec(r =>
    ensures
        r == is_call_of(json(*of), name@),
)]
pub(super) fn calls(of: &Json, name: &str) -> bool {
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

/// The type that the end of a custom table's column says.
#[verus_spec(r =>
    ensures
        r == suffix_type(name@),
)]
pub(super) fn suffixed(name: &str) -> Type {
    let (mut before, mut last) = (None, None);
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == name@,
            match last {
                Some(c) => it.index@ > 0 && c == name@[it.index@ - 1],
                None => it.index@ == 0,
            },
            match before {
                Some(c) => it.index@ > 1 && c == name@[it.index@ - 2],
                None => it.index@ <= 1,
            },
    ))]
    for c in name.chars() {
        before = last;
        last = Some(c);
    }
    match (before, last) {
        (Some('_'), Some('s')) => Type::Str,
        (Some('_'), Some('d')) => Type::Real,
        (Some('_'), Some('b')) => Type::Bool,
        (Some('_'), Some('t')) => Type::Time,
        (Some('_'), Some('g')) => Type::Guid,
        _ => Type::Unknown,
    }
}

/// The same of a column that no table is known to have.
pub(super) fn custom(name: &str) -> Type {
    if name == "TimeGenerated" {
        Type::Time
    } else {
        suffixed(name)
    }
}

/// A plan of one row without columns: what a `print` has below it.
#[verus_spec(r =>
    ensures
        is_one_row(r),
)]
pub(super) fn one_row() -> Plan {
    let one = Term::constant(Constant::Int(1));
    proof_decl! { let ghost term = one; }
    let (names, rows) = (vec!["$one".to_owned()], vec![vec![one]]);
    proof! {
        assert(rows@[0]@ =~= seq![term]);
        assert(is_one(names@, rows@, term));
    }
    Plan::values(names, rows)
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
    use super::{
        Constant, Is, Term, custom, is_guid, is_no_guid, long_part, negated_bits, one_as,
        read_guid, read_span, read_time, real_from, real_text, suffixed, text_as, whole_part,
        written_whole,
    };
    use crate::form::Predicate;
    use crate::kql::types::Type;

    #[test]
    fn a_real_is_negated_by_its_sign() {
        for of in [0.0_f64, 1.5, -2.25, f64::MAX, f64::INFINITY] {
            assert_eq!(negated_bits(of.to_bits()).to_bits(), (-of).to_bits());
        }
    }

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

    #[test]
    fn a_whole_number_that_a_real_holds_is_the_nearest_real() {
        for whole in [0, 1, -1, 5, 9_007_199_254_740_992, -9_007_199_254_740_992] {
            #[expect(clippy::cast_precision_loss, reason = "the nearest real is the answer")]
            let nearest = whole as f64;
            assert_eq!(
                real_from(whole).map(f64::to_bits),
                Some(nearest.to_bits()),
                "{whole}"
            );
        }
    }

    #[test]
    fn a_whole_number_is_written_with_its_digits_and_sign() {
        for whole in [0, 7, -7, 10, 4_294_967_296, i64::MAX, i64::MIN] {
            assert_eq!(written_whole(whole), whole.to_string(), "{whole}");
        }
    }

    #[test]
    fn a_text_is_read_as_a_time_a_timespan_or_a_guid_by_the_trusted_readers() {
        assert!(
            matches!(read_time("2024-01-01"), Some(Constant::Time(n)) if n == 1_704_067_200_000_000_000)
        );
        assert!(read_time("not a time").is_none());
        assert!(matches!(read_span("1h"), Some(Constant::Duration(d)) if d.0 == 3_600_000_000_000));
        assert!(read_span("nonsense").is_none());
        let guid = "74BE27DE-1E4E-49D9-B579-FE0B331D3642";
        assert!(matches!(read_guid(guid), Some(Constant::Text(t)) if t == guid.to_lowercase()));
        assert!(read_guid("74be27de1e4e49d9b579fe0b331d3642").is_none());
    }

    #[test]
    fn a_text_is_read_as_a_constant_of_the_type_it_is_converted_to() {
        let read = |text: &str, to| text_as(text, to);
        assert!(matches!(read("5", Type::Int), Some(Constant::Int(5))));
        assert!(matches!(read("-5", Type::Long), Some(Constant::Int(-5))));
        assert!(read("2147483648", Type::Int).is_none());
        assert!(matches!(
            read("2147483648", Type::Long),
            Some(Constant::Int(2_147_483_648))
        ));
        assert!(matches!(
            read("TRUE", Type::Bool),
            Some(Constant::Bool(true))
        ));
        assert!(matches!(
            read("False", Type::Bool),
            Some(Constant::Bool(false))
        ));
        assert!(read("yes", Type::Bool).is_none());
        assert!(matches!(read("short", Type::Guid), Some(Constant::Missing)));
        assert!(read("x", Type::Str).is_none());
        assert!(read("x", Type::Dyn).is_none());
    }

    #[test]
    fn a_list_of_one_is_told_from_its_element_but_for_a_column() {
        let s = || Term::field("s", None);
        let exact = |of: Term| super::is_exact(of.draft());
        for name in ["split", "list", "get", "slice", "capture", "parse_json"] {
            assert!(exact(Term::call(name, vec![s()])), "{name}");
        }
        assert!(exact(Term::text("a")));
        assert!(!exact(s()), "a column");
        assert!(!exact(Term::call("lower", vec![s()])));
        let either = |a: Term, b: Term| Term::call("coalesce", vec![a, b]);
        let list = || Term::call("list", vec![s()]);
        assert!(exact(either(list(), list())));
        assert!(!exact(either(list(), s())));
        assert!(!exact(either(s(), list())));
        assert!(exact(either(Term::call("parse_json", vec![s()]), s())));
        let case = |of: Term, other: Option<Term>| {
            Term::choose(vec![(Predicate::present(s()), of)], other)
        };
        assert!(exact(case(list(), None)) && exact(case(list(), Some(list()))));
        assert!(!exact(case(s(), None)) && !exact(case(list(), Some(s()))));
    }

    #[test]
    fn a_guid_has_a_dash_at_each_of_its_four_places_and_a_hex_digit_at_none_of_them() {
        let guid = "74be27de-1e4e-49d9-b579-fe0b331d3642";
        assert!(is_guid(guid));
        assert!(is_guid(&guid.to_uppercase()));
        for dash in [8, 13, 18, 23] {
            let mut text = guid.to_owned();
            text.replace_range(dash..=dash, "a");
            assert!(!is_guid(&text), "a digit at {dash}");
            assert!(read_guid(&text).is_none(), "a digit at {dash}");
        }
        for digit in [0, 7, 9, 12, 14, 17, 19, 22, 24, 35] {
            let mut text = guid.to_owned();
            text.replace_range(digit..=digit, "-");
            assert!(!is_guid(&text), "a dash at {digit}");
        }
        assert!(!is_guid(guid.trim_start_matches('7')));
        assert!(!is_guid(&format!("{guid}0")));
    }

    #[test]
    fn a_custom_column_says_its_type_at_its_end() {
        for (name, ty) in [
            ("Host_s", Type::Str),
            ("a_b_d", Type::Real),
            ("_b", Type::Bool),
            ("Seen_t", Type::Time),
            ("Id_g", Type::Guid),
            ("Host_S", Type::Unknown),
            ("Host_ss", Type::Unknown),
            ("Hosts", Type::Unknown),
            ("s", Type::Unknown),
            ("_", Type::Unknown),
            ("", Type::Unknown),
            ("TimeGenerated", Type::Unknown),
        ] {
            assert_eq!(suffixed(name), ty, "{name}");
        }
        assert_eq!(custom("TimeGenerated"), Type::Time);
        assert_eq!(custom("Host_s"), Type::Str);
    }

    #[test]
    fn a_whole_constant_typed_as_a_real_is_written_as_one_by_a_conversion_to_a_string() {
        let profile = crate::kql::profile().expect("KQL's profile is read");
        let converted = one_as(
            profile,
            Term::constant(Constant::Int(5)),
            Type::Real,
            Type::Str,
        );
        let (value, _) = converted.as_constant().expect("a constant");
        assert!(
            matches!(&value.kind, Is::Str(text) if text == "5.0"),
            "{:?}",
            value.kind
        );
        let converted = one_as(
            profile,
            Term::constant(Constant::Int(-7)),
            Type::Real,
            Type::Str,
        );
        let (value, _) = converted.as_constant().expect("a constant");
        assert!(
            matches!(&value.kind, Is::Str(text) if text == "-7.0"),
            "{:?}",
            value.kind
        );
    }
}
