//! `in(x, a, b)`: whether a value is one of some others, as `x IN (a, b)` asks.
use super::Val;
#[cfg(verus_keep_ghost)]
use super::among::{is_among, told_among};
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller, lemma_argument_taken, lemma_call_is};
#[cfg(verus_keep_ghost)]
use super::reach::{
    are_as_many, lemma_reach_back, lemma_reach_many, lemma_reach_part, reads_back, told_reach,
};
#[cfg(verus_keep_ghost)]
use super::said::{lemma_truth_is, lemma_value_said_stays};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_no_list, lemma_side, of_a_list, side};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, asked, compare_holds, cut_free, lemma_cut_free_chain, made_said, told_condition,
    told_covered, told_made, told_truth, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_has_text;
use crate::form::Predicate;
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{self, is_value, one_of, same_number};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{gone, items, several, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{element_text, holds, same_texts, some};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, as_number, as_text_of, call_made, chosen, settled};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On};
use crate::spl::plain::Expr;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Says, Sign};
use crate::spl::table::Table;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::lemma_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, listed, one, texts, two_to};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The calls of `in` that are proved: with a value and another at least.
pub(in crate::spl) open spec fn is_in(name: Text, args: Seq<Expr>) -> bool {
    name == "in"@ && args.len() >= 2
}

// ---- One value and another
/// Two numbers are one where they stand at one place.
#[verifier::spinoff_prover]
proof fn lemma_same_number(a: Value, b: Value)
    requires
        a is Int || a is Real,
        b is Int || b is Real,
    ensures
        same_number(a, b) == (keys(key(a), key(b)) is Tied),
{
    let scale = two_to(1074) as int;
    lemma_scale(1074);
    if a is Int && b is Int {
        let (n, m) = (a->Int_0, b->Int_0);
        assert((n * scale == m * scale) == (n == m)) by (nonlinear_arith)
            requires
                scale > 0,
        ;
    }
    if a is Real && b is Real {
        let (n, m) = (
            opentide_semantics::number::fraction(a).0,
            opentide_semantics::number::fraction(b).0,
        );
        assert((n * scale == m * scale) == (n == m)) by (nonlinear_arith)
            requires
                scale > 0,
        ;
    }
}

/// A power of two is more than nothing.
proof fn lemma_scale(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_scale((n - 1) as nat);
    }
}

/// A number is a whole one or a double.
proof fn lemma_is_number(v: Value)
    ensures
        number(v) matches Some(n) ==> n is Int || n is Real,
{
    reveal(read_number);
}

/// What a value that is no list is: itself, with a text, and a number is a whole one or a
/// double.
spec fn is_plain(a: Meant) -> bool {
    &&& some(a.v)
    &&& one(a.v) == a.v
    &&& !(a.v is List)
    &&& as_text(side(a)) is Some
    &&& number(side(a)) matches Some(n) ==> n is Int || n is Real
    &&& a.ty is Num ==> number(side(a)) is Some
}

#[verifier::spinoff_prover]
proof fn lemma_plain(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        some(a.v),
        !(a.v is List),
    ensures
        is_plain(a),
{
    lemma_side(x, w, at, a);
    lemma_no_list(x, w, at, a);
    lemma_has_text(side(a));
    lemma_is_number(side(a));
}

/// Two values that are no lists are one to `in` where `=` holds of them.
#[verifier::spinoff_prover]
proof fn lemma_single(a: Meant, b: Meant)
    requires
        is_plain(a),
        is_plain(b),
        reads_back(a),
        reads_back(b),
        !(a.ty is Bool),
        !(b.ty is Bool),
    ensures
        (is_value(a, b) == Some(true)) == compare_holds(Sign::Eq, a, b),
{
    hide(same_number);
    hide(key);
    hide(keys);
    hide(number);
    hide(as_text);
    hide(texts);
    let (s, t) = (as_text(side(a))->0, as_text(side(b))->0);
    lemma_texts(s, t);
    if let (Some(m), Some(n)) = (as_number(a), as_number(b)) {
        lemma_same_number(m, n);
    }
    if s == t {
        assert((number(side(a)) is Some) == (number(side(b)) is Some));
    }
}

/// A value of a list and its text.
proof fn lemma_items(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        a.v is List,
        some(a.v),
    ensures
        several(a),
        one(a.v) == a.v,
        items(a) == listed(a.v),
        forall|i: int|
            0 <= i < items(a).len() ==> element_text(#[trigger] items(a)[i]) == Some(
                text_in(items(a)[i]),
            ),
{
    lemma_no_list(x, w, at, a);
    let all = listed(a.v);
    assert forall|i: int| 0 <= i < all.len() implies element_text(#[trigger] all[i]) == Some(
        text_in(all[i]),
    ) by {
        assert(of_a_list(all[i]));
        lemma_has_text(all[i]);
    }
}

/// Two lists are one where `=` holds of them.
#[verifier::spinoff_prover]
proof fn lemma_two_lists(x: Val, y: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_val(x, w, at, a),
        told_val(y, w, at, b),
        some(a.v),
        some(b.v),
        a.v is List,
        b.v is List,
        !(a.ty is Bool),
        !(b.ty is Bool),
    ensures
        (is_value(a, b) == Some(true)) == compare_holds(Sign::Eq, a, b),
{
    hide(element_text);
    hide(text_in);
    lemma_items(x, w, at, a);
    lemma_items(y, w, at, b);
    let (all, others) = (items(a), items(b));
    let (s, t) = (all.map_values(|v: Value| text_in(v)), others.map_values(|v: Value| text_in(v)));
    if s == t {
        assert(s.len() == t.len());
        assert forall|i: int| 0 <= i < all.len() implies element_text(#[trigger] all[i])
            == element_text(others[i]) by {
            assert(s[i] == t[i]);
        }
    }
    if same_texts(all, others) {
        assert forall|i: int| 0 <= i < s.len() implies s[i] == t[i] by {
            assert(element_text(all[i]) == element_text(others[i]));
        }
        assert(s =~= t);
    }
}

/// A value is another to `in` where `=` holds of the two.
#[verifier::spinoff_prover]
proof fn lemma_is_value(x: Val, y: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_val(x, w, at, a),
        told_val(y, w, at, b),
        reads_back(a),
        reads_back(b),
        are_as_many(a, b),
        !(a.ty is Bool),
        !(b.ty is Bool),
    ensures
        (is_value(a, b) == Some(true)) == compare_holds(Sign::Eq, a, b),
{
    if some(a.v) && some(b.v) {
        if a.v is List && b.v is List {
            lemma_two_lists(x, y, w, at, a, b);
        } else {
            lemma_plain(x, w, at, a);
            lemma_plain(y, w, at, b);
            lemma_single(a, b);
        }
    }
}

/// It holds where `=` does with one of the values.
#[verifier::spinoff_prover]
proof fn lemma_holds(tested: Val, values: Seq<Val>, w: World, at: Scope, a: Meant, bs: Seq<Meant>)
    requires
        told_among(tested, values, w, at, a, bs),
        reads_back(a),
        !(a.ty is Bool),
        forall|j: int|
            0 <= j < bs.len() ==> reads_back(#[trigger] bs[j]) && are_as_many(a, bs[j]) && !(
            bs[j].ty is Bool),
    ensures
        holds(one_of(a, bs)) == is_among(a, bs),
        one_of(a, bs).ty is Bool,
        one_of(a, bs).v is Bool || one_of(a, bs).v is Missing,
{
    hide(is_value);
    hide(compare_holds);
    hide(reads_back);
    hide(are_as_many);
    assert forall|j: int| 0 <= j < bs.len() implies (is_value(a, #[trigger] bs[j]) == Some(true))
        == compare_holds(Sign::Eq, a, bs[j]) by {
        assert(told_val(values[j], w, at, bs[j]));
        lemma_is_value(tested, values[j], w, at, a, bs[j]);
    }
    if is_among(a, bs) {
        let j = choose|j: int| 0 <= j < bs.len() && compare_holds(Sign::Eq, a, #[trigger] bs[j]);
        assert(is_value(a, bs[j]) == Some(true));
    }
    if exists|j: int| 0 <= j < bs.len() && is_value(a, #[trigger] bs[j]) == Some(true) {
        let j = choose|j: int| 0 <= j < bs.len() && is_value(a, #[trigger] bs[j]) == Some(true);
        assert(compare_holds(Sign::Eq, a, bs[j]));
    }
}

// ---- What the meaning says of a call
/// It is a condition, and chooses nothing.
#[verifier::spinoff_prover]
proof fn lemma_no_other(args: Seq<Meant>)
    ensures
        chosen("in"@, args) is None,
        !crate::spl::meaning::calls::texts::is_one("in"@),
        !crate::spl::meaning::calls::lists::is_one("in"@),
        conditions::is_one("in"@),
        "in"@ != "mvfilter"@,
        "in"@ != "mvmap"@,
        "in"@ != "split"@,
{
    letters!["isnull" "isnotnull" "if" "case" "validate" "coalesce" "ifnull" "nullif" "null" "true"
        "false" "len" "length" "lower" "upper" "trim" "ltrim" "rtrim" "substr" "replace"
        "urldecode" "md5" "sha1" "sha256" "sha512" "tostring" "mvfilter" "mvmap" "split"
        "mvappend" "mvcount" "mvdedup" "mvfind" "mvindex" "mvjoin" "mvsort" "mvzip" "in"];
}

/// The type check finds a condition.
#[verifier::spinoff_prover]
proof fn lemma_in_type(of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "in"@, args),
    ensures
        told_condition(of),
{
    letters!["if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null" "in"];
    reveal(told_condition);
}

/// What the meaning gives of a call of it.
#[verifier::spinoff_prover]
proof fn lemma_given(on: On, args: Seq<Meant>, written: Seq<Expr>)
    requires
        args.len() == written.len(),
        args.len() >= 2,
    ensures
        call_made(on, "in"@, args, written) == one_of(args[0], args.skip(1)),
{
    hide(one_of);
    hide(chosen);
    hide(crate::spl::meaning::calls::texts::given);
    hide(crate::spl::meaning::calls::lists::given);
    lemma_no_other(args);
    reveal(crate::spl::meaning::calls::given);
    letters!["isnum" "isstr" "isint" "match" "like" "cidrmatch" "in"];
}

/// What a condition gives, a call keeps.
proof fn lemma_settled(cols: Layout, of: Expr, made: Meant)
    requires
        made.v is Bool || made.v is Missing,
    ensures
        settled(cols, of, made) == made,
{
}

/// `in`, by the test of its values.
#[verifier::spinoff_prover]
proof fn lemma_in_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    all: Seq<Val>,
    r: Predicate,
)
    requires
        calls_it(of, "in"@, args),
        args.len() >= 2,
        all.len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> value_said(me, table, args[i], #[trigger] all[i]),
        forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>| #[trigger]
            told_among(all[0], all.skip(1), w, at, a, bs) ==> true_when(w, r, at, is_among(a, bs)),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(one_of);
    hide(is_among);
    hide(reads_back);
    hide(are_as_many);
    let cols = table.layout(me.elements());
    lemma_in_type(of, args);
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            let given = args.map_values(|e: Expr| told_made(on, e));
            let (a, bs) = (given[0], given.skip(1));
            assert forall|i: int| 0 <= i < given.len() implies told_val(all[i], w, at, given[i])
                && reads_back(#[trigger] given[i]) && (i > 0 ==> are_as_many(given[0], given[i]))
                && !(given[i].ty is Bool) by {
                lemma_argument_taken(cols, of, "in"@, args, i);
                lemma_reach_part(on, of, i);
                lemma_reach_back(on, of, i);
                lemma_reach_many(on, of, i);
                assert(value_said(me, table, args[i], all[i]));
            }
            let values = all.skip(1);
            assert forall|j: int| 0 <= j < bs.len() implies told_val(
                #[trigger] values[j],
                w,
                at,
                bs[j],
            ) && reads_back(bs[j]) && are_as_many(a, bs[j]) && !(bs[j].ty is Bool) by {
                assert(values[j] == all[j + 1] && bs[j] == given[j + 1]);
            }
            assert(told_among(all[0], values, w, at, a, bs));
            lemma_holds(all[0], values, w, at, a, bs);
            lemma_no_other(given);
            lemma_call_is(on, of, "in"@, args);
            lemma_given(on, given, args);
            lemma_settled(on.cols, of, one_of(a, bs));
            lemma_truth_is(on, of);
        }
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// `in(x, a, b)`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "in"@, args@),
            args@.len() >= 2,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *of, 1int,
    )]
    pub(super) fn in_call(&mut self, of: &Expr, args: &[Expr], table: &Table) -> Predicate {
        proof! { lemma_argument_smaller(*of, 0); }
        let tested = self.value(&args[0], table);
        let mut values: Vec<Val> = Vec::new();
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                calls_it(*of, "in"@, args@),
                1 <= i <= args@.len(),
                values@.len() == i - 1,
                self.stays_but_aside(*old(self)),
                cut_free(*self, *old(self)) ==> value_said(*old(self), *table, args@[0], tested),
                cut_free(*self, *old(self)) ==> forall|k: int|
                    0 <= k < i - 1 ==> value_said(*old(self), *table, args@[k + 1], #[trigger] values@[k]),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost (before, was) = (*self, values@); }
            proof! { lemma_argument_smaller(*of, i as int); }
            let one = self.value(&args[i], table);
            values.push(one);
            proof! {
                self.lemma_aside_trans(before, *old(self));
                if cut_free(*self, *old(self)) {
                    lemma_cut_free_chain(*old(self), before, *self);
                    lemma_value_said_stays(before, *old(self), *table, args@[i as int], one);
                    assert forall|k: int| 0 <= k < i implies value_said(*old(self), *table,
                        args@[k + 1], #[trigger] values@[k]) by {
                        if k < i - 1 {
                            assert(values@[k] == was[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost before = *self; }
        let r = self.one_of(of.at.span, &tested, &values);
        proof! {
            self.lemma_aside_trans(before, *old(self));
            if cut_free(*self, *old(self)) {
                lemma_cut_free_chain(*old(self), before, *self);
                let all = seq![tested] + values@;
                assert(all.skip(1) =~= values@);
                assert forall|k: int| 0 <= k < args@.len() implies value_said(*old(self), *table,
                    args@[k], #[trigger] all[k]) by {
                    if k > 0 {
                        assert(all[k] == values@[k - 1]);
                        assert(value_said(*old(self), *table, args@[k - 1 + 1], values@[k - 1]));
                    }
                }
                lemma_in_said(*old(self), *table, *of, args@, all, r);
            }
        }
        r
    }
}
