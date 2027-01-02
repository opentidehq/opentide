//! The calls of functions of lists that are proved: `mvcount`, `mvindex`, `mvjoin`, `mvsort`,
//! `mvdedup` and `mvfind`.
#[cfg(verus_keep_ghost)]
use super::called::is_one;
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller};
use super::choose::unless_empty;
#[cfg(verus_keep_ghost)]
use super::chosen_said::told_vals;
use super::finds::matches;
#[cfg(verus_keep_ghost)]
use super::finds::{is_found, one_found};
use super::listed::{appended, as_held, each_once, in_order, index_of, least, part_of, placed_at};
#[cfg(verus_keep_ghost)]
use super::listed::{at_place, by_key, in_a_row, in_line, of_all, once, only, part_from, shaped};
#[cfg(verus_keep_ghost)]
use super::listed_said::{
    found_in, given_as, is_list_call, lemma_append_said, lemma_append_worth, lemma_at_worth,
    lemma_count_worth, lemma_found_worth, lemma_join_text, lemma_join_worth, lemma_joined_by_said,
    lemma_list_said, lemma_once_worth, lemma_one_told, lemma_part_worth, lemma_sort_worth,
    lemma_values,
};
#[cfg(verus_keep_ghost)]
use super::said::lemma_value_said_stays;
use super::sides::texts_of;
#[cfg(verus_keep_ghost)]
use super::sides::{as_its_text, lemma_side, side};
use super::sums::Check;
use super::text_calls::place;
#[cfg(verus_keep_ghost)]
use super::texts_said::lemma_text_side;
#[cfg(verus_keep_ghost)]
use super::texts_said::place_written;
use super::{DEEP, Types, Val, levels, told_text};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, cut_free, lemma_cut_free_chain, lemma_uncovered, made_said, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, how_many, lemma_mapped_worth, over_each, per_text, together};
use crate::called::{join, mapped, size};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::{all_values, reads};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::many;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{lists, text_given};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::plain;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::Checked;
use crate::spl::plain::{Expr, Says};
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_worth, lemma_plain_gives, lemma_settled_gives, tells, there, true_when,
    worth,
};
use crate::worked::first_there;
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use crate::worked::only_where;
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// What a function of a list does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Of<'a> {
    /// `mvcount`.
    Count,
    /// `mvindex` of one place.
    At(i64),
    /// `mvindex` from one place to another.
    Part(i64, i64),
    /// `mvjoin`, by what is written between the values.
    Joined(&'a str),
    /// `mvsort`.
    Sorted,
    /// `mvdedup`.
    Once,
    /// `mvfind`, by its pattern.
    Found(&'a str),
}

/// Whether a part of a list from one place to another is one that is cut here.
#[verus_spec(r => ensures r == in_line(first as int, last as int))]
pub(super) fn is_in_line(first: i64, last: i64) -> bool {
    if first >= 0 {
        last < 0 || first <= last
    } else {
        last < 0 && first <= last
    }
}

/// What a function of a list does, by its name and what is written.
#[verus_spec(r =>
    ensures
        r matches Some(how) ==> how.names(name@, args@) && args@.len() > 0,
        r matches Some(Of::Part(first, last)) ==> first > i64::MIN && last > i64::MIN,
        r is None ==> !is_list_call(name@, args@),
)]
pub(super) fn listed_of<'a>(name: &str, args: &'a [Expr]) -> Option<Of<'a>> {
    proof! { letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind"]; }
    if name == "mvindex" {
        if args.len() == 2 {
            let at = place(&args[1])?;
            return Some(Of::At(at));
        }
        if args.len() == 3 {
            let first = place(&args[1])?;
            let last = place(&args[2])?;
            if is_in_line(first, last) {
                return Some(Of::Part(first, last));
            }
        }
        return None;
    }
    if name == "mvjoin" || name == "mvfind" {
        if args.len() == 2 {
            return match &args[1].says {
                Says::Text(text) => Some(if name == "mvjoin" {
                    Of::Joined(text.as_str())
                } else {
                    Of::Found(text.as_str())
                }),
                _ => None,
            };
        }
        return None;
    }
    if args.len() != 1 {
        return None;
    }
    if name == "mvcount" {
        Some(Of::Count)
    } else if name == "mvsort" {
        Some(Of::Sorted)
    } else if name == "mvdedup" {
        Some(Of::Once)
    } else {
        None
    }
}

/// The one value, or what the others give where there is none.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, u: Value| #[trigger] two_worth(w, of, several, at, v, u)
            ==> worth(w, r, at, if only(v) is Missing { u } else { only(v) }),
)]
pub(super) fn one_or(of: Term, several: Term) -> Term {
    let single = least(of);
    let r = first_there(single, several);
    proof! {
        assert forall|w: World, at: Scope, v: Value, u: Value| #[trigger] two_worth(w, of, several, at, v, u)
            implies worth(w, r, at, if only(v) is Missing { u } else { only(v) }) by {
            assert(two_worth(w, single, several, at, only(v), u));
        }
    }
    r
}

/// `mvcount`, which is 0 of the list without values that `makemv` leaves.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            ==> worth(w, r, at, Of::Count.gives(a).v),
)]
fn count_term(x: &Val) -> Term {
    let own = x.plain();
    proof_decl! { let ghost bare = own; }
    let r = size(own);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            implies worth(w, r, at, Of::Count.gives(a).v) by {
            lemma_side(*x, w, at, a);
            lemma_values(*x, w, at, a);
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, bare, at, side(a)));
            lemma_count_worth(*x, w, at, a);
        }
    }
    r
}

/// `mvindex` of one place.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x.term, at, v) ==> worth(w, r, at, at_place(v, place as int)),
)]
fn at_term(x: &Val, place: i64) -> Term {
    let own = x.term.again();
    proof_decl! { let ghost given = own; }
    let r = placed_at(own, place);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, x.term, at, v)
            implies worth(w, r, at, at_place(v, place as int)) by {
            assert(worth(w, given, at, v));
        }
    }
    r
}

/// `mvindex` of two places.
#[verus_spec(r =>
    requires
        in_line(first as int, last as int),
        first > i64::MIN && last > i64::MIN,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            ==> worth(w, r, at, Of::Part(first, last).gives(a).v),
)]
fn part_term(x: &Val, first: i64, last: i64) -> Term {
    let own = x.term.again();
    proof_decl! { let ghost given = own; }
    let cut = part_of(own, first, last);
    proof_decl! { let ghost part = cut; }
    let r = as_held(cut);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            implies worth(w, r, at, Of::Part(first, last).gives(a).v) by {
            lemma_values(*x, w, at, a);
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, given, at, a.v));
            lemma_part_worth(*x, w, at, a, first, last);
            assert(worth(w, part, at, part_from(a.v, first as int, last as int)));
        }
    }
    r
}

/// `mvjoin` of what may be a list.
#[verus_spec(r =>
    requires
        x.list,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            ==> worth(w, r, at, plain(Of::Joined(by).gives(a).v)),
)]
fn joined_term(x: &Val, by: &str, emptied: bool) -> Term {
    let own = x.plain();
    proof_decl! { let ghost bare = own; }
    let own = if emptied { unless_empty(own) } else { own };
    let same = own.again();
    proof_decl! { let ghost (first, second) = (own, same); }
    let between = told_text(by);
    let whole = join(same, between);
    let r = one_or(own, whole);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            implies worth(w, r, at, plain(Of::Joined(by).gives(a).v)) by {
            lemma_side(*x, w, at, a);
            assert(worth(w, x.term, at, a.v));
            lemma_values(*x, w, at, a);
            assert(worth(w, bare, at, side(a)));
            assert(worth(w, first, at, side(a)));
            assert(worth(w, second, at, side(a)));
            assert(worth(w, between, at, Value::Str(by@)));
            lemma_join_worth(*x, w, at, a, by);
            let u = per_text(Value::Str(by@), |by: Text| together(listed(side(a)), by));
            assert(two_worth(w, first, whole, at, side(a), u));
        }
    }
    r
}

/// `mvsort` of what may be a list: one that `makemv` leaves without a value gives nothing.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && Of::Sorted.reached(a)
            ==> worth(w, r, at, Of::Sorted.gives(a).v),
)]
fn sorted_term(x: &Val, emptied: bool) -> Term {
    let own = x.term.again();
    proof_decl! { let ghost given = own; }
    let texts = texts_of(x);
    proof_decl! { let ghost each = texts; }
    let whole = in_order(texts);
    proof_decl! { let ghost all = whole; }
    let whole = if emptied { unless_empty(whole) } else { whole };
    let r = one_or(own, whole);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && Of::Sorted.reached(a)
            implies worth(w, r, at, Of::Sorted.gives(a).v) by {
            let v = over_each(side(a), |v: Value| as_its_text(v));
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, each, at, v));
            lemma_sort_worth(*x, w, at, a);
            let made = of_all(v, by_key());
            assert(worth(w, all, at, made));
            let u = if emptied && !there(made) { Value::Missing } else { made };
            assert(two_worth(w, given, whole, at, a.v, u));
            lemma_values(*x, w, at, a);
        }
    }
    r
}

/// `mvdedup` of what may be a list.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && Of::Once.reached(a)
            ==> worth(w, r, at, Of::Once.gives(a).v),
)]
fn once_term(x: &Val) -> Term {
    let own = x.term.again();
    proof_decl! { let ghost given = own; }
    let whole = each_once(own);
    proof_decl! { let ghost all = whole; }
    let r = as_held(whole);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && Of::Once.reached(a)
            implies worth(w, r, at, Of::Once.gives(a).v) by {
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, given, at, a.v));
            lemma_once_worth(*x, w, at, a);
            assert(worth(w, all, at, of_all(a.v, once())));
        }
    }
    r
}

/// Whether a pattern is found in each value.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            ==> worth(w, r, at, over_each(side(a), found_in(pattern@))),
)]
fn where_found(x: &Val, pattern: &str) -> Term {
    let own = x.plain();
    let element = Term::element("it");
    proof_decl! { let ghost (given, each) = (own, element); }
    let test = matches(element, pattern);
    proof_decl! { let ghost asks = test; }
    let sure = Predicate::settle(test);
    proof_decl! { let ghost settled = sure; }
    let hit = Term::bool(sure);
    proof_decl! { let ghost make = hit; }
    let r = mapped(own, "it", hit);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            implies worth(w, r, at, over_each(side(a), found_in(pattern@))) by {
            let v = side(a);
            lemma_side(*x, w, at, a);
            lemma_values(*x, w, at, a);
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, given, at, v));
            let f = found_in(pattern@);
            assert forall|i: int| 0 <= i < listed(v).len() implies worth(
                w, make, at.element(0, "it"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                let e = listed(v)[i];
                let here = at.element(0, "it"@, e);
                assert(here.elements["it"@] == e);
                assert forall|t: means::Term| #[trigger] says_term(each.formal(), t) implies gives(w, t, here, e) by {
                    lemma_plain_gives(w, t, here, e);
                }
                assert(worth(w, each, here, e));
                assert(true_when(w, asks, here, one_found(e, pattern@)));
                assert(one(e) == e && listed(e) == seq![e]);
                assert(one_found(e, pattern@) == is_found(e, pattern@)) by {
                    assert(listed(one(e))[0] == e);
                }
                assert forall|t: means::Term| #[trigger] says_term(make.formal(), t) implies gives(w, t, here, f(e)) by {
                    let p = *t->Bool_0;
                    assert(says(settled.formal(), p));
                    let q = *p->Settle_0;
                    assert(tells(w, q, here, one_found(e, pattern@)));
                    lemma_settled_gives(w, q, here, one_found(e, pattern@));
                }
            }
            lemma_mapped_worth(w, r, given, "it"@, make, at, v, f);
        }
    }
    r
}

/// `mvfind`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && Of::Found(pattern).reached(a)
            ==> worth(w, r, at, Of::Found(pattern).gives(a).v),
)]
fn found_term(x: &Val, pattern: &str) -> Term {
    let hits = where_found(x, pattern);
    let yes = Constant::Bool(true);
    let first = Term::constant(yes);
    let r = index_of(hits, first);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && Of::Found(pattern).reached(a)
            implies worth(w, r, at, Of::Found(pattern).gives(a).v) by {
            lemma_found_worth(*x, w, at, a, pattern);
            lemma_constant_worth(w, yes, first, at);
            assert(two_worth(w, hits, first, at, over_each(side(a), found_in(pattern@)), Value::Bool(true)));
        }
    }
    r
}

/// `mvjoin` by what is computed in the row; where that is none or several, there is nothing.
#[verus_spec(r =>
    ensures
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_val(*x, w, at, a) && #[trigger] told_val(*by, w, at, b)
            ==> worth(w, r.term, at, given_as(r.kind, lists::join(a, b)).v),
        r.kind == Of::Joined("").holds(x.kind, x.list),
        r.list == false,
        r.types == Of::Joined("").may_be(*x),
        r.whole_of is None,
        r.check.says() == Checked::Str,
)]
fn joined_by(x: &Val, by: &Val, emptied: bool) -> Val {
    let single = by.is_single(true);
    proof_decl! { let ghost one = single; }
    let made = made_by(Of::Joined(""), x, emptied);
    let term = if x.list {
        let own = x.plain();
        proof_decl! { let ghost first = own; }
        let same = x.plain();
        proof_decl! { let ghost second = same; }
        let between = by.plain();
        proof_decl! { let ghost third = between; }
        let whole = join(same, between);
        proof_decl! { let ghost all = whole; }
        let either = one_or(own, whole);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_val(*x, w, at, a) && #[trigger] told_val(*by, w, at, b) && text_given(b) is Some
                implies worth(w, either, at, plain(lists::join(a, b).v)) by {
                lemma_side(*x, w, at, a);
                lemma_side(*by, w, at, b);
                lemma_text_side(*by, w, at, b);
                let s = text_given(b)->0;
                assert(worth(w, x.term, at, a.v));
                assert(worth(w, by.term, at, b.v));
                assert(worth(w, first, at, side(a)));
                assert(worth(w, second, at, side(a)));
                assert(worth(w, third, at, side(b)));
                lemma_join_text(*x, w, at, a, s);
                let u = per_text(side(b), |t: Text| together(listed(side(a)), t));
                assert(u == together(listed(side(a)), s));
                assert(worth(w, all, at, u));
                assert(two_worth(w, first, whole, at, side(a), u));
                assert(lists::join(a, b) == lists::join(a, Meant { v: Value::Str(s), ty: Ty::Str })) by {
                    assert(text_given(Meant { v: Value::Str(s), ty: Ty::Str }) == Some(s));
                }
            }
        }
        either
    } else {
        x.term.again()
    };
    proof_decl! { let ghost joined = term; }
    let r = Val {
        term: only_where(single, term),
        ..made
    };
    proof! {
        reveal_strlit("");
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_val(*x, w, at, a) && #[trigger] told_val(*by, w, at, b)
            implies worth(w, r.term, at, given_as(r.kind, lists::join(a, b)).v) by {
            lemma_side(*x, w, at, a);
            lemma_values(*x, w, at, a);
            lemma_side(*by, w, at, b);
            lemma_values(*by, w, at, b);
            lemma_text_side(*by, w, at, b);
            assert(true_when(w, one, at, is_one(b)));
            assert(is_one(b) == (text_given(b) is Some));
            if is_one(b) {
                let v = given_as(r.kind, lists::join(a, b)).v;
                if x.list {
                    assert(v == plain(lists::join(a, b).v));
                } else {
                    assert(lists::join(a, b) == Of::Joined("").gives(a)) by {
                        reveal(Of::gives);
                        assert(text_given(Meant { v: Value::Str(""@), ty: Ty::Str }) == Some(""@));
                    }
                    lemma_term_is(Of::Joined(""), *x, w, at, a);
                    lemma_one_told(Of::Joined(""), *x, w, at, a);
                    assert(worth(w, x.term, at, a.v));
                }
                assert(worth(w, joined, at, v));
                assert(one_case(w, one, joined, at, true, v));
            }
        }
    }
    r
}

/// What a function of a list gives of a value, as a term.
#[verus_spec(r =>
    requires
        how matches Of::Part(first, last) ==> in_line(first as int, last as int) && first > i64::MIN && last > i64::MIN,
    ensures
        plainly(x.term.formal()) ==> plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && how.reached(a)
            ==> worth(w, r, at, given_as(how.holds(x.kind, x.list), how.gives(a)).v),
)]
fn term_of(how: Of<'_>, x: &Val, emptied: bool) -> Term {
    let r = match how {
        Of::Count => count_term(x),
        Of::At(at) => at_term(x, at),
        Of::Part(first, last) => part_term(x, first, last),
        Of::Found(pattern) => found_term(x, pattern),
        Of::Joined(by) if x.list => joined_term(x, by, emptied),
        Of::Sorted if x.list => sorted_term(x, emptied),
        Of::Once if x.list => once_term(x),
        _ => x.term.again(),
    };
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && how.reached(a)
            implies worth(w, r, at, given_as(how.holds(x.kind, x.list), how.gives(a)).v) by {
            assert(worth(w, x.term, at, a.v));
            lemma_term_is(how, *x, w, at, a);
        }
    }
    r
}

verus! {

/// What the terms are worth is what the column has.
#[verifier::spinoff_prover]
proof fn lemma_term_is(how: Of, x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        how.reached(a),
        how matches Of::Part(first, last) ==> in_line(first as int, last as int),
    ensures
        !(how is Joined && x.list) ==> given_as(how.holds(x.kind, x.list), how.gives(a)).v
            == how.gives(a).v,
        how is Joined && x.list ==> given_as(how.holds(x.kind, x.list), how.gives(a)).v == plain(
            how.gives(a).v,
        ),
        how matches Of::At(i) ==> how.gives(a).v == at_place(a.v, i as int),
        (how is Joined || how is Sorted || how is Once) && !x.list ==> how.gives(a).v == a.v,
{
    lemma_values(x, w, at, a);
    if !(how is Joined && x.list) {
        super::listed_said::lemma_no_time(how, x, w, at, a);
    }
    if let Of::At(i) = how {
        lemma_at_worth(x, w, at, a, i);
    }
    if !x.list {
        lemma_one_told(how, x, w, at, a);
    }
}

} // verus!
/// Whether what it gives is told by the type that a row's value has.
#[verus_spec(r => ensures r == how.is_guessed(*x))]
fn is_guessed(how: Of<'_>, x: &Val) -> bool {
    x.list
        && matches!(x.kind, Kind::Num)
        && matches!(how, Of::At(_) | Of::Part(..) | Of::Sorted | Of::Once)
}

/// A value of the column that a function of a list makes.
#[verus_spec(r =>
    ensures
        r.term == term,
        r.kind == how.holds(x.kind, x.list),
        r.list == how.has_several(x.list),
        r.types == how.may_be(*x),
        r.whole_of is None,
        r.check.says() == how.checks(),
)]
fn as_made(how: Of<'_>, x: &Val, term: Term) -> Val {
    if matches!(how, Of::Count | Of::Found(_)) {
        return Val {
            term,
            kind: Kind::Num,
            list: false,
            types: Types::of(Kind::Num),
            check: Check::Num,
            whole: true,
            whole_of: None,
        };
    }
    let joined = matches!(how, Of::Joined(_)) && x.list && !matches!(x.kind, Kind::Str);
    Val {
        term,
        kind: if joined { Kind::Text } else { x.kind },
        list: matches!(how, Of::Part(..) | Of::Sorted | Of::Once) && x.list,
        types: Types {
            field: x.types.field,
            num: x.types.num,
            text: x.types.text || x.list,
        },
        check: Check::Str,
        whole: x.whole,
        whole_of: None,
    }
}

/// What a function of a list makes of a value.
#[verus_spec(r =>
    requires
        how matches Of::Part(first, last) ==> in_line(first as int, last as int) && first > i64::MIN && last > i64::MIN,
    ensures
        plainly(x.term.formal()) ==> plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && how.reached(a)
            ==> worth(w, r.term, at, given_as(r.kind, how.gives(a)).v),
        r.kind == how.holds(x.kind, x.list),
        r.list == how.has_several(x.list),
        r.types == how.may_be(*x),
        r.whole_of is None,
        r.check.says() == how.checks(),
)]
pub(super) fn made_by(how: Of<'_>, x: &Val, emptied: bool) -> Val {
    as_made(how, x, term_of(how, x, emptied))
}

#[verus_verify]
impl Lowering<'_> {
    /// A call of a function of a list.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(name, args) && how.names(name@, args@) && args@.len() > 0 && args@[0] == *x,
            how matches Of::Part(first, last) ==> first > i64::MIN && last > i64::MIN,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn list_call(&mut self, of: &Expr, how: Of<'_>, x: &Expr, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let value = self.value(x, table);
        proof_decl! { let ghost after = *self; }
        proof! { after.lemma_aside_self(); }
        if is_guessed(how, &value) {
            // One of a list of numbers is a text to Splunk, of digits.
            self.guess(of.at.span);
        }
        proof_decl! { let ghost told = *self; }
        let r = made_by(how, &value, self.emptied);
        proof! {
            told.lemma_aside_trans(after, start);
            if cut_free(told, start) {
                lemma_cut_free_chain(start, after, told);
                lemma_list_call(start, *table, *of, how, value, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }

    /// `mvjoin` by what is computed.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(name, args) && name@ == "mvjoin"@ && args@.len() == 2 && args@[0] == *x && args@[1] == *by,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn join_call(&mut self, of: &Expr, x: &Expr, by: &Expr, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); lemma_argument_smaller(*of, 1); }
        let value = self.value(x, table);
        proof_decl! { let ghost after = *self; }
        let between = self.value(by, table);
        proof_decl! { let ghost told = *self; }
        let r = joined_by(&value, &between, self.emptied);
        proof! {
            told.lemma_aside_trans(after, start);
            if cut_free(told, start) {
                lemma_cut_free_chain(start, after, told);
                lemma_value_said_stays(after, start, *table, *by, between);
                if let Says::Call(_, all) = &of.says {
                    assert(calls_it(*of, "mvjoin"@, all@));
                    lemma_joined_by_said(start, *table, *of, all@, value, between, r);
                }
            }
        }
        // Not `if_not_too_large`: only the depth was a limit here.
        if levels(r.term.draft()) > DEEP {
            self.session.too_large(of.at.span);
            proof_decl! { let ghost cut = *self; }
            proof! { self.lemma_aside_large(told); }
            let r = self.unknown(of, table);
            proof! {
                self.lemma_aside_trans(cut, told);
                self.lemma_aside_trans(told, start);
                self.lemma_aside_cuts(cut);
                told.lemma_aside_cuts(start);
            }
            return r;
        }
        r
    }
}

/// The values of several as Splunk has them, one after another.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Seq<Meant>| #[trigger] told_vals(of@, w, at, a)
            ==> worth(w, r, at, many(all_values(a), Ty::Str).v),
)]
fn appended_term(of: &[Val]) -> Term {
    let mut terms: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            terms@.len() == i,
            forall|w: World, at: Scope, k: int, v: Value| #![trigger worth(w, terms@[k], at, v)]
                0 <= k < i ==> forall|a: Meant| #[trigger] told_val(of@[k], w, at, a) && v == side(a) ==> worth(w, terms@[k], at, v),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost had = terms@; }
        let own = of[i].plain();
        proof_decl! { let ghost given = own; }
        terms.push(own);
        proof! {
            assert forall|w: World, at: Scope, k: int, a: Meant| 0 <= k < i + 1 && #[trigger] told_val(of@[k], w, at, a)
                implies #[trigger] worth(w, terms@[k], at, side(a)) by {
                if k < i {
                    assert(terms@[k] == had[k]);
                } else {
                    lemma_side(of@[k], w, at, a);
                    assert(worth(w, of@[k].term, at, a.v));
                    assert(worth(w, given, at, side(a)));
                }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost given = terms@; }
    let whole = appended(terms);
    proof_decl! { let ghost all = whole; }
    let r = as_held(whole);
    proof! {
        assert forall|w: World, at: Scope, a: Seq<Meant>| #[trigger] told_vals(of@, w, at, a)
            implies worth(w, r, at, many(all_values(a), Ty::Str).v) by {
            let sides = a.map_values(|a: Meant| side(a));
            assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], at, sides[k]) by {
                assert(told_val(of@[k], w, at, a[k]));
            }
            assert(all_worth(w, given, at, sides));
            lemma_append_worth(of@, w, at, a);
            assert(worth(w, all, at, Value::List(in_a_row(sides))));
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// `mvappend(a, b, …)`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "mvappend"@, args@),
            args@.len() >= 2,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn append_call(&mut self, of: &Expr, args: &[Expr], table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { old(self).lemma_aside_self(); }
        let mut vals: Vec<Val> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                start == *old(self),
                calls_it(*of, "mvappend"@, args@),
                self.stays_but_aside(start),
                vals@.len() == i,
                cut_free(*self, start) ==> forall|k: int| 0 <= k < i ==> value_said(start, *table, args@[k], #[trigger] vals@[k]),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost (before, had) = (*self, vals@); }
            proof! { lemma_argument_smaller(*of, i as int); }
            let value = self.value(&args[i], table);
            vals.push(value);
            proof! {
                self.lemma_aside_trans(before, start);
                if cut_free(*self, start) {
                    lemma_cut_free_chain(start, before, *self);
                    lemma_value_said_stays(before, start, *table, args@[i as int], value);
                    assert forall|k: int| 0 <= k < i + 1 implies value_said(start, *table, args@[k], #[trigger] vals@[k]) by {
                        if k < i {
                            assert(vals@[k] == had[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        let r = Val {
            term: appended_term(&vals),
            kind: Kind::Text,
            list: true,
            types: Types {
                field: false,
                num: false,
                text: true,
            },
            check: Check::Str,
            whole: false,
            whole_of: None,
        };
        proof! {
            if cut_free(*self, start) {
                lemma_append_said(start, *table, *of, args@, vals@, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

verus! {

/// Such a call is what the meaning says, or none that is taken.
proof fn lemma_list_call(me: Lowering, table: Table, of: Expr, how: Of, x: Val, r: Val)
    requires
        of.says matches Says::Call(name, args) && how.names(name@, args@) && args@.len() > 0
            && super::value_said(me, table, args@[0], x),
        !how.is_guessed(x),
        plainly(x.term.formal()) ==> plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && how.reached(a) ==> worth(
                w,
                r.term,
                at,
                given_as(r.kind, how.gives(a)).v,
            ),
        r.kind == how.holds(x.kind, x.list),
        r.list == how.has_several(x.list),
        r.types == how.may_be(x),
        r.whole_of is None,
        r.check.says() == how.checks(),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    if let Says::Call(name, args) = of.says {
        if how matches Of::Found(p) && !reads(p@) {
            letters!["isnull" "isnotnull" "isnum" "isstr" "like" "nullif" "null" "true" "false"
                "tostring" "match" "cidrmatch" "mvfind" "mvcount" "mvindex" "mvjoin" "mvsort"
                "mvdedup" "if" "case" "validate" "coalesce" "ifnull" "len" "length" "lower" "upper"
                "md5" "sha1" "sha256" "sha512" "trim" "ltrim" "rtrim" "substr" "mvappend"];
            lemma_uncovered(me, table, of);
        } else {
            lemma_list_said(me, table, of, how, (name@, args@), x, r);
        }
    }
}

} // verus!
