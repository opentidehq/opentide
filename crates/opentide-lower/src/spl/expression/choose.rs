//! The calls that choose a value: `if`, `case`, `validate`, `coalesce` and `ifnull`, with
//! `null()`, `true()` and `false()`.
//!
//! What they pick keeps its own type, which only a row says ([`Types`]): `coalesce(a, "5")` is a
//! field's or a text.
use super::called::{always, is_there, not_so};
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller};
#[cfg(verus_keep_ghost)]
use super::chosen_said::{
    all_true, as_known, asked_so, asks_of, by_pairs, chooses, columns_of, fixed_by, is_one_of,
    lemma_choice_said, lemma_literal_said, lemma_null_said, lemma_picked_holds, lemma_place,
    nulls_empty, pick, picks_by, place_of, there_of, told_vals, types_in, vals_of,
};
#[cfg(verus_keep_ghost)]
use super::connected::lemma_test_said_stays;
#[cfg(verus_keep_ghost)]
use super::said::{lemma_plain_is, lemma_value_said_stays};
#[cfg(verus_keep_ghost)]
use super::sides::lemma_side;
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, cut_free, has, lemma_cut_free_chain, made_said, test_said, told_val, value_said,
};
use super::{Types, Val, is_too_large_a_choice};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, comes_out, lemma_call_worth};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, says, says_term};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::some;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{column, either, one_column, one_of, picked};
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::either::lemma_is_coalesce;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, tells, there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use crate::worked::only_where;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

// ---- What is known of one of some values
/// The type of one of two; `null()` counts for none.
#[verus_spec(r => ensures r.says() == either(a.says(), b.says()))]
const fn either_check(a: Check, b: Check) -> Check {
    match (a, b) {
        (Check::Null, _) => b,
        (_, Check::Null)
        | (Check::Field, Check::Field)
        | (Check::Str, Check::Str)
        | (Check::Num, Check::Num)
        | (Check::Several, Check::Several) => a,
        _ => Check::Any,
    }
}

/// The kind that two share, else a text's.
#[verus_spec(r => ensures r == (if a == b { a } else { Kind::Text }))]
const fn either_kind(a: Kind, b: Kind) -> Kind {
    match (a, b) {
        (Kind::Num, Kind::Num) | (Kind::Time, Kind::Time) | (Kind::Str, Kind::Str) => a,
        _ => Kind::Text,
    }
}

/// What is known of one of some values.
#[verus_verify]
pub(super) struct Fixed {
    pub(super) kind: Kind,
    pub(super) list: bool,
    pub(super) types: Types,
    pub(super) check: Check,
}

/// What is known of the one of some values that is picked, from the last to the first.
#[verus_spec(r =>
    ensures
        r.kind == picked(columns_of(of@), types_in(of@), 0, 1).kind,
        r.list == picked(columns_of(of@), types_in(of@), 0, 1).list,
        r.check.says() == one_of(types_in(of@), 0, 1),
        is_one_of(r.kind, r.list, r.types, of@),
)]
pub(super) fn fixed(of: &[Val]) -> Fixed {
    let mut found: Option<(Kind, bool)> = None;
    let mut types = Types {
        field: false,
        num: false,
        text: false,
    };
    let mut check = Check::Null;
    let mut i = of.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            match (found, one_column(columns_of(of@), types_in(of@), i as int, 1)) {
                (Some(a), Some(b)) => a.0 == b.kind && a.1 == b.list,
                (None, None) => true,
                _ => false,
            },
            check.says() == one_of(types_in(of@), i as int, 1),
            forall|k: int, ty: Ty| i <= k < of@.len() && #[trigger] has(of@[k].types, ty) ==> has(types, ty),
        decreases i,
    ))]
    while i > 0 {
        proof_decl! { let ghost (was, had) = (i as int, types); }
        i -= 1;
        let one = &of[i];
        proof! {
            assert(columns_of(of@)[i as int].kind == one.kind && columns_of(of@)[i as int].list == one.list);
            assert(types_in(of@)[i as int] == one.check.says());
        }
        types = one.types.or(types);
        if !matches!(one.check, Check::Null) {
            found = match found {
                Some((kind, list)) => Some((either_kind(one.kind, kind), one.list || list)),
                None => Some((one.kind, one.list)),
            };
        }
        check = either_check(one.check, check);
        proof! {
            assert forall|k: int, ty: Ty| i <= k < of@.len() && #[trigger] has(of@[k].types, ty) implies has(types, ty) by {
                if k >= was {
                    assert(has(had, ty));
                }
            }
        }
    }
    let (kind, list) = match found {
        Some(of) => of,
        None => (Kind::Text, false),
    };
    proof! {
        assert forall|k: int| #![trigger of@[k]] 0 <= k < of@.len() && !(of@[k].check is Null) implies {
            &&& kind is Text || of@[k].kind == kind
            &&& of@[k].list ==> list
        } by {
            lemma_picked_holds(of@, 0, k);
        }
    }
    Fixed {
        kind,
        list,
        types,
        check,
    }
}

/// Whether no value that has the type of `null()` can be there.
#[verus_spec(r => ensures r ==> nulls_empty(of@))]
pub(super) fn are_nulls_empty(of: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| #![trigger of@[k]] 0 <= k < i && of@[k].check is Null ==> of@[k].types == (Types {
                field: false,
                num: false,
                text: false,
            }),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let types = of[i].types;
        if matches!(of[i].check, Check::Null) && (types.field || types.num || types.text) {
            return false;
        }
        i += 1;
    }
    true
}

// ---- The term that picks
verus! {

/// The value at the place of the first that holds; the last where there is one more value
/// than there are conditions, and nothing else.
pub(super) open spec fn value_at(so: Seq<bool>, of: Seq<Value>) -> Value {
    if place_of(so) < of.len() {
        of[place_of(so)]
    } else {
        Value::Missing
    }
}

/// The values that are picked from, as the call's column has them.
spec fn known_as(kind: Kind, a: Seq<Meant>) -> Seq<Value> {
    a.map_values(|a: Meant| as_known(kind, a.v))
}

/// Which of some values are there.
spec fn there_in(of: Seq<Value>) -> Seq<bool> {
    of.map_values(|v: Value| !(v is Missing))
}

/// What is picked is so by the values as the column has them.
proof fn lemma_value_at(kind: Kind, so: Seq<bool>, a: Seq<Meant>)
    ensures
        value_at(so, known_as(kind, a)) == as_known(kind, pick(so, a).v),
{
    lemma_place(so);
    if place_of(so) < a.len() {
        assert(known_as(kind, a)[place_of(so)] == as_known(kind, a[place_of(so)].v));
    }
}

/// The first value that is there is the first of those that are kept.
proof fn lemma_kept_first(e: Env, of: Seq<Value>)
    ensures
        ({
            let left = of.filter(
                |v: Value|
                    !(v is Missing) && !(taken(e, means::Choice::Set(false)) && v == Value::Str(
                        Seq::empty(),
                    )),
            );
            value_at(there_in(of), of) == if left.len() == 0 {
                Value::Missing
            } else {
                left[0]
            }
        }),
    decreases of.len(),
{
    reveal(Seq::filter);
    let kept = |v: Value|
        !(v is Missing) && !(taken(e, means::Choice::Set(false)) && v == Value::Str(Seq::empty()));
    assert(!taken(e, means::Choice::Set(false)));
    let so = there_in(of);
    lemma_place(so);
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_kept_first(e, less);
        lemma_place(there_in(less));
        let (k, j) = (place_of(there_in(less)), place_of(so));
        assert(there_in(less) =~= so.drop_last());
        if k < less.len() {
            assert(so[k]);
            assert(j == k) by {
                if j < k {
                    assert(!there_in(less)[j]);
                    assert(so[j]);
                }
            }
        } else {
            assert(j >= less.len()) by {
                if j < less.len() {
                    assert(!there_in(less)[j]);
                    assert(so[j]);
                }
            }
        }
        assert(of.last() == of[of.len() - 1]);
        assert(so[of.len() - 1] == !(of.last() is Missing));
    }
}

/// `coalesce` gives the first value that is there.
#[verifier::spinoff_prover]
proof fn lemma_coalesced(w: World, r: Term, args: Seq<Term>, at: Scope, of: Seq<Value>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false)
                && crate::made::terms_say(each(args), xs) && crate::made::says_function(
                crate::made::call_json("coalesce"@, each(args)),
                f,
            )),
        all_worth(w, args, at, of),
    ensures
        worth(w, r, at, value_at(there_in(of), of)),
{
    let v = value_at(there_in(of), of);
    let f = means::Function::Coalesce { empty: means::Choice::Set(false) };
    lemma_kept_first(w.env, of);
    assert(comes_out(w.env, f, of, v)) by {
        reveal(call);
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == f && crate::made::terms_say(
        each(args),
        xs,
    )) by {
        if let means::Term::Call(g, _, _) = x {
            lemma_is_coalesce(each(args), g);
        }
    }
    lemma_call_worth(w, r, f, args, at, of, v);
}

} // verus!

/// The values that a call may pick, as its column has them: a time is its seconds where the
/// column is not of times. Where a field may be a list of no value (`emptied`), that is nothing.
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|w: World, at: Scope, a: Seq<Meant>| #[trigger] told_vals(of@, w, at, a)
            ==> all_worth(w, r@, at, known_as(kind, a)),
)]
fn terms_as(kind: Kind, of: &[Val], emptied: bool) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|w: World, at: Scope, a: Seq<Meant>, k: int| #![trigger told_vals(of@, w, at, a), out@[k]]
                told_vals(of@, w, at, a) && 0 <= k < i ==> worth(w, out@[k], at, as_known(kind, a[k].v)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost had = out@; }
        let one = term_as(kind, &of[i]);
        proof_decl! { let ghost bare = one; }
        let one = if emptied && of[i].list {
            unless_empty(one)
        } else {
            one
        };
        out.push(one);
        proof! {
            assert forall|w: World, at: Scope, a: Seq<Meant>, k: int| #![trigger told_vals(of@, w, at, a), out@[k]]
                told_vals(of@, w, at, a) && 0 <= k < i + 1 implies worth(w, out@[k], at, as_known(kind, a[k].v)) by {
                if k < i {
                    assert(out@[k] == had[k]);
                } else {
                    assert(told_val(of@[k], w, at, a[k]));
                    assert(worth(w, bare, at, as_known(kind, a[k].v)));
                    lemma_never_empty(kind, of@[k], w, at, a[k]);
                }
            }
        }
        i += 1;
    }
    out
}

/// A list, or nothing where it has no value: `makemv` leaves such a field, which Splunk takes
/// for one that is not there.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, list, at, v) ==> worth(w, r, at, if there(v) { v } else { Value::Missing }),
)]
pub(in crate::spl) fn unless_empty(list: Term) -> Term {
    let same = list.again();
    let asks = is_there(same, true);
    proof_decl! { let ghost test = asks; }
    let r = only_where(asks, list);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, list, at, v)
            implies worth(w, r, at, if there(v) { v } else { Value::Missing }) by {
            assert(worth(w, same, at, v));
            assert(one_case(w, test, list, at, there(v), v));
        }
    }
    r
}

verus! {

/// A value that the meaning gives is nothing, or is there, also as a column has it.
proof fn lemma_never_empty(kind: Kind, of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        as_known(kind, a.v) is Missing || there(as_known(kind, a.v)),
{
    lemma_side(of, w, at, a);
}

} // verus!

/// One of them.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a)
            ==> worth(w, r, at, as_known(kind, a.v)),
)]
fn term_as(kind: Kind, of: &Val) -> Term {
    if matches!(kind, Kind::Time) {
        let r = of.term.again();
        proof! {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a)
                implies worth(w, r, at, as_known(kind, a.v)) by {
                assert(worth(w, of.term, at, a.v));
            }
        }
        return r;
    }
    let r = of.plain();
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a)
            implies worth(w, r, at, as_known(kind, a.v)) by {
            lemma_plain_is(of.kind, of.list, a.v);
            assert(worth(w, of.term, at, a.v));
        }
    }
    r
}

/// The first value whose test holds; the last where there is one more value than tests.
#[verus_spec(r =>
    requires
        tests@.len() <= terms@.len() <= tests@.len() + 1,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, of: Seq<Value>, so: Seq<bool>| #![trigger all_worth(w, terms@, at, of), all_true(w, tests@, at, so)]
            all_worth(w, terms@, at, of) && all_true(w, tests@, at, so) ==> worth(w, r, at, value_at(so, of)),
)]
#[expect(
    clippy::explicit_counter_loop,
    reason = "Verus has no specification of `enumerate`"
)]
fn by_tests(tests: Vec<Predicate>, terms: &[Term]) -> Term {
    let mut cases: Vec<(Predicate, Term)> = Vec::new();
    let mut i = 0;
    let otherwise = if terms.len() > tests.len() {
        Some(terms[tests.len()].again())
    } else {
        None
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == tests@,
            i == iter.index(),
            cases@.len() == i,
            tests@.len() <= terms@.len(),
            forall|k: int| #![trigger cases@[k]] 0 <= k < i ==> cases@[k].0 == tests@[k]
                && cases@[k].1.formal() == terms@[k].formal(),
    ))]
    for test in tests {
        cases.push((test, terms[i].again()));
        i += 1;
    }
    proof_decl! { let ghost (given, last) = (cases@, otherwise); }
    let r = Term::choose(cases, otherwise);
    proof! {
        assert forall|w: World, at: Scope, of: Seq<Value>, so: Seq<bool>| #![trigger all_worth(w, terms@, at, of), all_true(w, tests@, at, so)]
            all_worth(w, terms@, at, of) && all_true(w, tests@, at, so) implies worth(w, r, at, value_at(so, of)) by {
            let u = value_at(so, of);
            let n = place_of(so);
            lemma_place(so);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, u) by {
                let ps = x->Choose_0;
                let other = x->Choose_1;
                assert(crate::made::cases_say(given, ps));
                assert forall|k: int| 0 <= k < ps.len() implies tells(w, (#[trigger] ps[k]).0, at, so[k]) by {
                    assert(says(given[k].0.formal(), ps[k].0));
                    assert(true_when(w, tests@[k], at, so[k]));
                }
                if n < ps.len() {
                    assert(says_term(given[n].1.formal(), ps[n].1));
                    assert(worth(w, terms@[n], at, of[n]));
                } else if last is Some {
                    assert(worth(w, terms@[n], at, of[n]));
                    assert(says_term(terms@[n].formal(), *other->Some_0));
                }
                lemma_choose_gives(w, ps, other, at, n, so, u);
            }
        }
    }
    r
}

/// The first value that is there.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, of: Seq<Value>| #[trigger] all_worth(w, terms@, at, of)
            ==> worth(w, r, at, value_at(there_in(of), of)),
)]
fn by_presence(terms: Vec<Term>) -> Term {
    let r = Term::call("coalesce", terms);
    proof! {
        assert forall|w: World, at: Scope, of: Seq<Value>| #[trigger] all_worth(w, terms@, at, of)
            implies worth(w, r, at, value_at(there_in(of), of)) by {
            lemma_coalesced(w, r, terms@, at, of);
        }
    }
    r
}

/// A value, or another where it is none.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value| #![trigger worth(w, one, at, a), worth(w, other, at, b)]
            worth(w, one, at, a) && worth(w, other, at, b) ==> worth(w, r, at, if a is Missing { b } else { a }),
)]
pub(in crate::spl) fn or_else(one: Term, other: Term) -> Term {
    proof_decl! { let ghost terms = seq![one, other]; }
    let all = vec![one, other];
    proof! { assert(all@ =~= terms); }
    let r = by_presence(all);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value| #![trigger worth(w, one, at, a), worth(w, other, at, b)]
            worth(w, one, at, a) && worth(w, other, at, b) implies worth(w, r, at, if a is Missing { b } else { a }) by {
            let of = seq![a, b];
            assert(all_worth(w, terms, at, of));
            let so = there_in(of);
            lemma_place(so);
            assert(so[0] == !(a is Missing) && so[1] == !(b is Missing));
            assert(of[0] == a && of[1] == b);
        }
    }
    r
}

verus! {

/// Which values are there is so of them as the column has them.
#[verifier::spinoff_prover]
proof fn lemma_there(kind: Kind, of: Seq<Val>, w: World, at: Scope, a: Seq<Meant>)
    requires
        told_vals(of, w, at, a),
    ensures
        there_in(known_as(kind, a)) =~= there_of(a),
{
    assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] known_as(kind, a)[i] is Missing)
        == some(a[i].v) by {
        assert(told_val(of[i], w, at, a[i]));
        lemma_side(of[i], w, at, a[i]);
    }
}

} // verus!

/// What is known of the one of some values that a call picks, which for `if` is by its two
/// values, also where both are `null()`.
#[verus_spec(r =>
    requires
        two ==> of@.len() == 2,
    ensures
        forall|name: Seq<char>, made: Val| name == (if two { "if"@ } else { "case"@ }) && made.kind == r.kind
            && made.list == r.list && made.check == r.check ==> #[trigger] fixed_by(name, of@, made),
        is_one_of(r.kind, r.list, r.types, of@),
)]
fn known_of(of: &[Val], two: bool) -> Fixed {
    let mut known = fixed(of);
    if two && of.len() == 2 && matches!((of[0].check, of[1].check), (Check::Null, Check::Null)) {
        known.kind = either_kind(of[1].kind, of[0].kind);
        known.list = of[0].list || of[1].list;
    }
    proof! {
        letters!["if" "case" "validate"];
        reveal_with_fuel(one_column, 3);
        reveal_with_fuel(one_of, 3);
        if two {
            let (columns, types) = (columns_of(of@), types_in(of@));
            assert(columns[0] == column(of@[0].kind, of@[0].list) && columns[1] == column(of@[1].kind, of@[1].list));
            assert(types[0] == of@[0].check.says() && types[1] == of@[1].check.says());
        }
    }
    known
}

/// The term of these that the tests pick.
#[verus_spec(r =>
    requires
        0 < tests@.len() <= of@.len() <= tests@.len() + 1,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Seq<Meant>, so: Seq<bool>| #![trigger told_vals(of@, w, at, a), all_true(w, tests@, at, so)]
            told_vals(of@, w, at, a) && all_true(w, tests@, at, so) ==> worth(w, r, at, as_known(kind, pick(so, a).v)),
)]
fn tested_term(kind: Kind, of: &[Val], tests: Vec<Predicate>) -> Term {
    let terms = terms_as(kind, of, false);
    proof_decl! { let ghost asked = tests@; }
    let term = by_tests(tests, &terms);
    proof! {
        assert forall|w: World, at: Scope, a: Seq<Meant>, so: Seq<bool>| #![trigger told_vals(of@, w, at, a), all_true(w, asked, at, so)]
            told_vals(of@, w, at, a) && all_true(w, asked, at, so)
            implies worth(w, term, at, as_known(kind, pick(so, a).v)) by {
            assert(all_worth(w, terms@, at, known_as(kind, a)));
            lemma_value_at(kind, so, a);
        }
    }
    term
}

/// The term of the first of these that is there.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Seq<Meant>| #[trigger] told_vals(of@, w, at, a)
            ==> worth(w, r, at, as_known(kind, pick(there_of(a), a).v)),
)]
fn present_term(kind: Kind, of: &[Val], emptied: bool) -> Term {
    let terms = terms_as(kind, of, emptied);
    proof_decl! { let ghost given = terms@; }
    let term = by_presence(terms);
    proof! {
        assert forall|w: World, at: Scope, a: Seq<Meant>| #[trigger] told_vals(of@, w, at, a)
            implies worth(w, term, at, as_known(kind, pick(there_of(a), a).v)) by {
            assert(all_worth(w, given, at, known_as(kind, a)));
            lemma_there(kind, of@, w, at, a);
            lemma_value_at(kind, there_of(a), a);
        }
    }
    term
}

/// Whether each of these is a whole number, or `null()`: which numbers Splunk has as whole ones.
// unproved(no-promise): nothing is claimed of it, so what follows holds for either answer.
#[verus_spec]
pub(super) fn are_whole(of: &[Val]) -> bool {
    let mut some = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].whole {
            some = true;
        } else if !matches!(of[i].check, Check::Null) {
            return false;
        }
        i += 1;
    }
    some
}

/// The value of these that the tests pick, or the first that is there without a test.
#[verus_spec(r =>
    requires
        tests@.len() > 0 ==> tests@.len() <= of@.len() <= tests@.len() + 1,
        two ==> of@.len() == 2,
    ensures
        fixed_by(if two { "if"@ } else { "case"@ }, of@, r),
        is_one_of(r.kind, r.list, r.types, of@),
        r.whole_of is None,
        picks_by(of@, tests@, r),
)]
fn picked_from(of: &[Val], tests: Vec<Predicate>, two: bool, emptied: bool) -> Val {
    let known = known_of(of, two);
    let term = if tests.is_empty() {
        present_term(known.kind, of, emptied)
    } else {
        tested_term(known.kind, of, tests)
    };
    Val {
        term,
        kind: known.kind,
        list: known.list,
        types: known.types,
        check: known.check,
        whole: are_whole(of),
        whole_of: None,
    }
}

// ---- The calls
/// How a call chooses.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) enum Chooses {
    If,
    Case,
    Validate,
    Coalesce,
    Ifnull,
}

verus! {

impl Chooses {
    /// The function's name.
    pub(super) open spec fn name(self) -> Seq<char> {
        match self {
            Chooses::If => "if"@,
            Chooses::Case => "case"@,
            Chooses::Validate => "validate"@,
            Chooses::Coalesce => "coalesce"@,
            Chooses::Ifnull => "ifnull"@,
        }
    }
}

} // verus!

/// How a function of this name with so many arguments chooses.
#[verus_spec(r =>
    ensures
        r matches Some(it) ==> name@ == it.name() && chooses(name@, n as nat),
        r is None ==> !chooses(name@, n as nat),
)]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
pub(super) fn choice_of(name: &str, n: usize) -> Option<Chooses> {
    if name == "if" && n == 3 {
        Some(Chooses::If)
    } else if name == "case" && n >= 2 && n % 2 == 0 {
        Some(Chooses::Case)
    } else if name == "validate" && n >= 2 && n % 2 == 0 {
        Some(Chooses::Validate)
    } else if name == "coalesce" && n >= 1 {
        Some(Chooses::Coalesce)
    } else if name == "ifnull" && n >= 1 {
        Some(Chooses::Ifnull)
    } else {
        None
    }
}

verus! {

/// What the values and the tests of a call are to the meaning.
spec fn are_said(
    me: Lowering,
    table: Table,
    of: (Seq<Expr>, Seq<Expr>),
    wanted: bool,
    made: (Seq<Val>, Seq<Predicate>),
) -> bool {
    &&& made.0.len() == of.0.len() && made.1.len() == of.1.len()
    &&& forall|i: int| 0 <= i < of.0.len() ==> value_said(me, table, of.0[i], #[trigger] made.0[i])
    &&& forall|i: int|
        0 <= i < of.1.len() ==> asked_so(me, table, of.1[i], wanted, #[trigger] made.1[i])
}

/// One more value.
proof fn lemma_one_more_value(
    me: Lowering,
    was: Lowering,
    table: Table,
    of: (Seq<Expr>, Seq<Expr>),
    wanted: bool,
    made: (Seq<Val>, Seq<Predicate>),
    one: (Expr, Val),
)
    requires
        are_said(was, table, of, wanted, made),
        me.stays_but_aside(was),
        value_said(me, table, one.0, one.1),
    ensures
        are_said(was, table, (of.0.push(one.0), of.1), wanted, (made.0.push(one.1), made.1)),
{
    lemma_value_said_stays(me, was, table, one.0, one.1);
    assert forall|i: int| 0 <= i < of.0.len() + 1 implies value_said(
        was,
        table,
        of.0.push(one.0)[i],
        #[trigger] made.0.push(one.1)[i],
    ) by {
        if i < of.0.len() {
            assert(made.0.push(one.1)[i] == made.0[i]);
        }
    }
}

/// One more test.
proof fn lemma_one_more_test(
    me: Lowering,
    was: Lowering,
    table: Table,
    of: (Seq<Expr>, Seq<Expr>),
    wanted: bool,
    made: (Seq<Val>, Seq<Predicate>),
    one: (Expr, Predicate, Predicate),
)
    requires
        are_said(was, table, of, wanted, made),
        me.stays_but_aside(was),
        test_said(me, table, one.0, one.1),
        forall|w: World, at: Scope, so: bool| #[trigger]
            true_when(w, one.1, at, so) ==> true_when(w, one.2, at, so == wanted),
    ensures
        are_said(was, table, (of.0, of.1.push(one.0)), wanted, (made.0, made.1.push(one.2))),
{
    lemma_test_said_stays(me, was, table, one.0, one.1);
    assert(asked_so(was, table, one.0, wanted, one.2));
    assert forall|i: int| 0 <= i < of.1.len() + 1 implies asked_so(
        was,
        table,
        of.1.push(one.0)[i],
        wanted,
        #[trigger] made.1.push(one.2)[i],
    ) by {
        if i < of.1.len() {
            assert(made.1.push(one.2)[i] == made.1[i]);
        }
    }
}

} // verus!

verus! {

/// The values and the conditions among the first arguments of a call.
spec fn parts_until(name: Seq<char>, args: Seq<Expr>, n: int) -> (Seq<Expr>, Seq<Expr>)
    decreases n,
{
    if n <= 0 {
        (Seq::empty(), Seq::empty())
    } else {
        let had = parts_until(name, args, n - 1);
        if (name == "if"@ && n == 1) || (by_pairs(name) && n % 2 == 1) {
            (had.0, had.1.push(args[n - 1]))
        } else {
            (had.0.push(args[n - 1]), had.1)
        }
    }
}

/// How many there are, and which.
proof fn lemma_parts_until(name: Seq<char>, args: Seq<Expr>, n: int)
    requires
        0 <= n <= args.len(),
        name != "if"@,
    ensures
        ({
            let parts = parts_until(name, args, n);
            if by_pairs(name) {
                &&& parts.0.len() == n / 2 && parts.1.len() == (n + 1) / 2
                &&& forall|i: int|
                    0 <= i < parts.0.len() ==> #[trigger] parts.0[i] == args[2 * i + 1]
                &&& forall|i: int| 0 <= i < parts.1.len() ==> #[trigger] parts.1[i] == args[2 * i]
            } else {
                parts.0 =~= args.take(n) && parts.1.len() == 0
            }
        }),
    decreases n,
{
    if n > 0 {
        lemma_parts_until(name, args, n - 1);
    }
}

/// All of them are those that the meaning names.
#[verifier::spinoff_prover]
proof fn lemma_parts(name: Seq<char>, args: Seq<Expr>)
    requires
        chooses(name, args.len()),
    ensures
        parts_until(name, args, args.len() as int) == (vals_of(name, args), asks_of(name, args)),
{
    letters!["if" "case" "validate" "coalesce" "ifnull"];
    let parts = parts_until(name, args, args.len() as int);
    if name == "if"@ {
        reveal_with_fuel(parts_until, 4);
    } else {
        lemma_parts_until(name, args, args.len() as int);
    }
    assert(parts.0 =~= vals_of(name, args));
    assert(parts.1 =~= asks_of(name, args));
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// A call that chooses one of the values it is given.
    #[verus_spec(r =>
        requires
            calls_it(*of, how.name(), args@),
            chooses(how.name(), args@.len()),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn choose_call(
        &mut self,
        of: &Expr,
        how: Chooses,
        args: &[Expr],
        table: &Table,
    ) -> Val {
        proof_decl! { let ghost (start, name) = (*self, how.name()); }
        proof! {
            letters!["if" "case" "validate" "coalesce" "ifnull"];
            old(self).lemma_aside_self();
        }
        let wanted = !matches!(how, Chooses::Validate);
        let two = matches!(how, Chooses::If);
        let paired = matches!(how, Chooses::Case | Chooses::Validate);
        let mut vals: Vec<Val> = Vec::new();
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost mut parts = (Seq::<Expr>::empty(), Seq::<Expr>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                start == *old(self),
                calls_it(*of, name, args@),
                self.stays_but_aside(start),
                two == (name == "if"@),
                paired == by_pairs(name),
                parts == parts_until(name, args@, i as int),
                cut_free(*self, start) ==> are_said(start, *table, parts, wanted, (vals@, tests@)),
                vals@.len() == parts.0.len() && tests@.len() == parts.1.len(),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost before = *self; }
            proof_decl! { let ghost (had, asked) = (vals@, tests@); }
            proof! { lemma_argument_smaller(*of, i as int); }
            if two && i == 0 || paired && i % 2 == 0 {
                let test = self.test(&args[i], table);
                proof_decl! { let ghost bare = test; }
                let test = if wanted { test } else { not_so(test) };
                tests.push(test);
                proof! {
                    self.lemma_aside_trans(before, start);
                    if cut_free(*self, start) {
                        lemma_cut_free_chain(start, before, *self);
                        lemma_one_more_test(before, start, *table, parts, wanted, (had, asked), (args@[i as int], bare, test));
                    }
                    parts = (parts.0, parts.1.push(args@[i as int]));
                }
            } else {
                let value = self.value(&args[i], table);
                vals.push(value);
                proof! {
                    self.lemma_aside_trans(before, start);
                    if cut_free(*self, start) {
                        lemma_cut_free_chain(start, before, *self);
                        lemma_one_more_value(before, start, *table, parts, wanted, (had, asked), (args@[i as int], value));
                    }
                    parts = (parts.0.push(args@[i as int]), parts.1);
                }
            }
            i += 1;
        }
        proof! { lemma_parts(name, args@); }
        proof_decl! { let ghost before = *self; }
        if !are_nulls_empty(&vals) {
            // Never so: what has the type of `null()` is nothing.
            self.guess(of.at.span);
        }
        proof_decl! { let ghost asked = tests@; }
        let mut r = picked_from(&vals, tests, two, self.emptied);
        if matches!(how, Chooses::Validate) {
            // Splunk's check takes `validate` for a text.
            r.check = Check::Str;
        }
        proof! {
            before.lemma_aside_self();
            self.lemma_aside_trans(before, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, before, *self);
                lemma_choice_said(start, *table, *of, (name, args@), vals@, asked, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }

    /// A value, but for one that is too large or nests too deep for a module: a call that writes
    /// an argument twice doubles with each call within it.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            forall|was: Lowering| #[trigger] old(self).stays_but_aside(was) ==> {
                &&& final(self).stays_but_aside(was)
                &&& cut_free(*final(self), was) ==> cut_free(*old(self), was) && r == value
            },
    )]
    pub(super) fn if_not_too_large(&mut self, of: &Expr, value: Val, table: &Table) -> Val {
        proof! { old(self).lemma_aside_self(); }
        if is_too_large_a_choice(value.term.draft()) {
            self.session.too_large(of.at.span);
            proof_decl! { let ghost cut = *self; }
            proof! { self.lemma_aside_large(*old(self)); }
            let r = self.unknown(of, table);
            proof! {
                self.lemma_aside_trans(cut, *old(self));
                assert forall|was: Lowering| #[trigger] old(self).stays_but_aside(was) implies self.stays_but_aside(was)
                    && !cut_free(*self, was) by {
                    self.lemma_aside_trans(*old(self), was);
                    self.lemma_aside_cuts(cut);
                    old(self).lemma_aside_cuts(was);
                }
            }
            return r;
        }
        value
    }
}

/// `null()`.
#[verus_spec(r =>
    requires
        calls_it(*of, "null"@, Seq::empty()),
    ensures
        forall|me: Lowering, table: Table| #[trigger] made_said(me, table, *of, Made::Value(r)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract names the expression")
)]
pub(super) fn null_value(of: &Expr) -> Val {
    let nothing = Constant::Missing;
    let term = Term::constant(nothing);
    let r = Val {
        term,
        kind: Kind::Text,
        list: false,
        types: Types {
            field: false,
            num: false,
            text: false,
        },
        check: Check::Null,
        whole: false,
        whole_of: None,
    };
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Missing) by {
            lemma_constant_worth(w, nothing, term, at);
        }
        assert forall|me: Lowering, table: Table| #[trigger] made_said(me, table, *of, Made::Value(r)) by {
            lemma_null_said(me, table, *of, r);
        }
    }
    r
}

/// `true()` and `false()`.
#[verus_spec(r =>
    requires
        calls_it(*of, if so { "true"@ } else { "false"@ }, Seq::empty()),
    ensures
        forall|me: Lowering, table: Table| #[trigger] made_said(me, table, *of, Made::Test(r)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract names the expression")
)]
pub(super) fn literal(of: &Expr, so: bool) -> Predicate {
    let r = always(so);
    proof! {
        assert forall|me: Lowering, table: Table| #[trigger] made_said(me, table, *of, Made::Test(r)) by {
            lemma_literal_said(me, table, *of, so, r);
        }
    }
    r
}
