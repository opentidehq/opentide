//! `isint(x)`: a field's text of digits alone, with a sign or none, and `Infinity`; no text
//! that a function makes; and what the search computes where that is a whole number.
#[cfg(verus_keep_ghost)]
use super::among::{is_among, told_among};
use super::called::{a_text, always, both, either, not_so};
#[cfg(verus_keep_ghost)]
use super::called::{is_one, two_hold};
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller, lemma_argument_taken, lemma_call_is};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_numbers, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::lemma_truth_is;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_no_list, lemma_side, lemma_types, may_be_number, may_be_text, side};
#[cfg(verus_keep_ghost)]
use super::texted::cut_at;
use super::texted::without;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, asked, compare_holds, cut_free, lemma_cut_free_chain, made_said, told_condition,
    told_covered, told_made, told_truth, told_val, value_said,
};
use super::{Val, is_too_large_twice};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Predicate, Why};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{is_whole, whole_written};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::texts::cut_ends;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::holds;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, as_text_of, call_made, chosen, settled};
use crate::spl::plain::Expr;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Sign;
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::trimmed_end;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::lemma_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::leading;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The call of `isint`.
pub(in crate::spl) open spec fn is_whole_call(name: Text, args: Seq<Expr>) -> bool {
    name == "isint"@ && args.len() == 1
}

// ---- Which texts are whole numbers
/// Nothing or a sign.
spec fn is_sign(s: Text) -> bool {
    s == ""@ || s == "+"@ || s == "-"@
}

/// Whether each character is a digit.
spec fn all_digits(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9'
}

proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        (leading(s) == s.len()) == all_digits(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.skip(1);
        lemma_leading(t);
        if all_digits(t) && '0' <= s[0] <= '9' {
            assert forall|i: int| 0 <= i < s.len() implies '0' <= #[trigger] s[i] <= '9' by {
                if i > 0 {
                    assert(t[i - 1] == s[i]);
                }
            }
        }
        if all_digits(s) {
            assert forall|i: int| 0 <= i < t.len() implies '0' <= #[trigger] t[i] <= '9' by {
                assert(t[i] == s[i + 1]);
            }
        }
    }
}

/// What is left without the digits at the end, and where it ends.
proof fn lemma_left(s: Text, of: spec_fn(char) -> bool) -> (k: int)
    requires
        forall|c: char| #[trigger] of(c) == ('0' <= c <= '9'),
    ensures
        0 <= k <= s.len(),
        trimmed_end(s, of) == s.take(k),
        all_digits(s.skip(k)),
        k > 0 ==> !('0' <= s[k - 1] <= '9'),
    decreases s.len(),
{
    if s.len() > 0 && of(s.last()) {
        let t = s.drop_last();
        let k = lemma_left(t, of);
        assert(t.take(k) =~= s.take(k));
        assert forall|i: int| 0 <= i < s.skip(k).len() implies '0' <= #[trigger] s.skip(k)[i]
            <= '9' by {
            if i < t.skip(k).len() {
                assert(t.skip(k)[i] == s.skip(k)[i]);
            }
        }
        k
    } else {
        assert(s.take(s.len() as int) =~= s);
        s.len() as int
    }
}

/// What the search writes for the digits are they.
proof fn lemma_digits(c: char)
    ensures
        "0123456789"@.contains(c) == ('0' <= c <= '9'),
{
    letters!["0123456789"];
    let all = "0123456789"@;
    if '0' <= c && c <= '9' {
        let i = c as int - '0' as int;
        assert(all[i] == c);
    }
}

/// What is left of a text without the digits at its end.
spec fn left_of(s: Text) -> Text {
    cut_ends(false, true, "0123456789"@, s)
}

/// A whole number is written by a sign or none and then digits, one at least.
#[verifier::spinoff_prover]
proof fn lemma_written(s: Text)
    ensures
        whole_written(s) == (is_sign(left_of(s)) && !is_sign(s)),
{
    letters!["" "+" "-"];
    let of = |c: char| "0123456789"@.contains(c);
    assert forall|c: char| #[trigger] of(c) == ('0' <= c <= '9') by {
        lemma_digits(c);
    }
    let k = lemma_left(s, of);
    let left = left_of(s);
    assert(left == s.take(k));
    let signed = s.len() > 0 && (s[0] == '+' || s[0] == '-');
    let body = if signed {
        s.skip(1)
    } else {
        s
    };
    lemma_leading(body);
    assert(""@ =~= Seq::empty());
    if is_sign(left) {
        assert(left.len() == k);
        if k == 1 {
            assert(left[0] == s[0]);
            assert(s.skip(k) =~= body);
            assert(!is_sign(s) ==> s.len() > 1) by {
                if s.len() == 1 {
                    assert(s =~= left);
                }
            }
            assert(s.len() > 1 ==> !is_sign(s));
        } else {
            assert(k == 0);
            assert(s.skip(0) =~= s);
            if s.len() > 0 {
                assert(s.skip(0)[0] == s[0]);
                assert(!is_sign(s));
            }
            assert(body == s);
        }
    } else if whole_written(s) {
        // The last character that is left is no digit, so it is the sign.
        assert(k > 0) by {
            if k == 0 {
                assert(left =~= ""@);
            }
        }
        if signed {
            if k > 1 {
                assert(body[k - 2] == s[k - 1]);
            }
            assert(s.take(1) =~= seq![s[0]]);
            assert(is_sign(left)) by {
                assert(left =~= "+"@ || left =~= "-"@);
            }
        } else {
            assert(body[k - 1] == s[k - 1]);
        }
        assert(false);
    }
}

// ---- What the parts of the test say
/// A text, or nothing.
spec fn text_or(s: Option<Text>) -> Meant {
    Meant {
        v: match s {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        },
        ty: Ty::Str,
    }
}

/// Such a value is what a made text is.
proof fn lemma_text_told(r: Val, w: World, at: Scope, s: Option<Text>)
    requires
        plainly(r.term.formal()),
        worth(w, r.term, at, text_or(s).v),
        r.kind is Str,
        !r.list,
        r.types == super::types_of(Kind::Str),
        r.whole_of is None,
    ensures
        told_val(r, w, at, text_or(s)),
{
    let v = text_or(s).v;
    assert(listed(v) =~= seq![v]);
}

/// Three texts, or two.
spec fn signs() -> Seq<Meant> {
    seq![text_or(Some(""@)), text_or(Some("+"@)), text_or(Some("-"@))]
}

spec fn endless() -> Seq<Meant> {
    seq![text_or(Some("Infinity"@)), text_or(Some("-Infinity"@))]
}

/// A made text is equal to another where they are the same.
proof fn lemma_same(s: Option<Text>, t: Text)
    ensures
        compare_holds(Sign::Eq, text_or(s), text_or(Some(t))) == (s == Some(t)),
{
    assert(one(Value::Str(t)) == Value::Str(t));
    if let Some(s) = s {
        assert(one(Value::Str(s)) == Value::Str(s));
        lemma_texts(s, t);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_among(s: Option<Text>)
    ensures
        is_among(text_or(s), signs()) == (s matches Some(s) && is_sign(s)),
        is_among(text_or(s), endless()) == (s matches Some(s) && (s == "Infinity"@ || s
            == "-Infinity"@)),
{
    hide(compare_holds);
    hide(text_or);
    let (a, all, two) = (text_or(s), signs(), endless());
    lemma_same(s, ""@);
    lemma_same(s, "+"@);
    lemma_same(s, "-"@);
    lemma_same(s, "Infinity"@);
    lemma_same(s, "-Infinity"@);
    assert(compare_holds(Sign::Eq, a, all[0]) == (s == Some(""@)));
    assert(compare_holds(Sign::Eq, a, all[1]) == (s == Some("+"@)));
    assert(compare_holds(Sign::Eq, a, all[2]) == (s == Some("-"@)));
    assert(compare_holds(Sign::Eq, a, two[0]) == (s == Some("Infinity"@)));
    assert(compare_holds(Sign::Eq, a, two[1]) == (s == Some("-Infinity"@)));
}

/// The text of one value.
spec fn text_of(a: Meant) -> Option<Text> {
    if is_one(a) {
        as_text(side(a))
    } else {
        None
    }
}

/// The text is what the module casts the value to.
#[verifier::spinoff_prover]
proof fn lemma_text_of(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        as_kind(side(a), crate::words::Kind::Str, None) == text_or(text_of(a)).v,
{
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    if is_one(a) {
        crate::called::lemma_has_text(side(a));
    }
}

/// What `isint` says of a field.
#[verifier::spinoff_prover]
proof fn lemma_field(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        !may_be_text(of),
        !may_be_number(of),
        is_whole(a) is Some,
    ensures
        holds(is_whole(a)->0) == ((is_among(text_or(rested(a)), signs()) && !is_among(
            text_or(text_of(a)),
            signs(),
        )) || is_among(text_or(text_of(a)), endless())),
{
    hide(left_of);
    hide(whole_written);
    hide(is_among);
    hide(is_sign);
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    let s = text_of(a);
    lemma_among(s);
    lemma_among(rested(a));
    if let Some(s) = s {
        lemma_written(s);
    }
    if is_one(a) {
        lemma_types(of, w, at, a);
    }
}

/// And of a text that is made, and of a number of which the meaning says it.
#[verifier::spinoff_prover]
proof fn lemma_no_field(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        !of.types.field,
        is_whole(a) is Some,
    ensures
        !may_be_number(of) ==> !holds(is_whole(a)->0),
        !may_be_text(of) ==> holds(is_whole(a)->0) == is_one(a),
{
    lemma_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
    if is_one(a) {
        lemma_types(of, w, at, a);
    }
}

// ---- The call
/// What the meaning says of the call.
#[verifier::spinoff_prover]
proof fn lemma_whole_made(on: On, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "isint"@, args),
        args.len() == 1,
        told_reach(on, of),
    ensures
        is_whole(told_made(on, args[0])) is Some,
        told_made(on, of) == is_whole(told_made(on, args[0]))->0,
        told_made(on, of).ty is Bool,
{
    hide(settled);
    hide(calls::texts::is_one);
    hide(calls::lists::is_one);
    hide(calls::texts::given);
    hide(calls::lists::given);
    letters!["isint" "mvfilter" "mvmap" "isnull" "isnotnull" "if" "case" "validate" "coalesce" "ifnull"
        "nullif" "null" "true" "false" "isnum" "isstr"];
    let name = "isint"@;
    let values = args.map_values(|e: Expr| told_made(on, e));
    let a = told_made(on, args[0]);
    assert(values[0] == a);
    lemma_reach_numbers(on, of);
    lemma_call_is(on, of, name, args);
    lemma_no_text_or_list(name);
    assert(chosen(name, values) is None);
    assert(calls::given(on, name, values, args) == is_whole(a)) by {
        reveal(calls::given);
    }
    let made = is_whole(a)->0;
    assert(call_made(on, name, values, args) == made);
    assert(settled(on.cols, of, made) == made) by {
        reveal(settled);
    }
}

/// It is no function of texts or of lists.
#[verifier::spinoff_prover]
proof fn lemma_no_text_or_list(name: Text)
    requires
        name == "isint"@,
    ensures
        !calls::texts::is_one(name),
        !calls::lists::is_one(name),
{
    letters!["isint" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1" "sha256" "sha512"
        "substr" "tostring" "trim" "upper" "urldecode" "mvappend" "mvcount" "mvdedup" "mvfind"
        "mvindex" "mvjoin" "mvsort" "mvzip" "split"];
}

/// It is a condition to the type check.
#[verifier::spinoff_prover]
proof fn lemma_whole_type(of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "isint"@, args),
    ensures
        told_condition(of),
{
    letters!["isint" "isnull" "isnotnull" "isnum" "isstr" "like" "match" "cidrmatch" "if" "case"
        "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"];
    reveal(told_condition);
}

/// The call, by a test that holds where the meaning says so of the argument.
#[verifier::spinoff_prover]
proof fn lemma_whole_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    x: Val,
    r: Predicate,
)
    requires
        calls_it(of, "isint"@, args),
        args.len() == 1,
        value_said(me, table, args[0], x),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) && is_whole(a) is Some ==> true_when(
                w,
                r,
                at,
                holds(is_whole(a)->0),
            ),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(is_whole);
    let cols = table.layout(me.elements());
    lemma_whole_type(of, args);
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "isint"@, args, 0);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            lemma_reach_part(on, of, 0);
            lemma_whole_made(on, of, args);
            lemma_truth_is(on, of);
            assert(told_val(x, w, at, told_made(on, args[0])));
        }
    }
}

} // verus!

/// A made text, by its term.
#[verus_spec(r =>
    ensures
        r.term == term && !r.list,
        plainly(term.formal()) ==> forall|w: World, at: Scope, s: Option<Text>|
            worth(w, term, at, text_or(s).v) ==> #[trigger] told_val(r, w, at, text_or(s)),
)]
fn made_text(term: crate::form::Term) -> Val {
    let r = Val::made(term, Kind::Str);
    proof! {
        if plainly(term.formal()) {
            assert forall|w: World, at: Scope, s: Option<Text>|
                worth(w, term, at, text_or(s).v) implies #[trigger] told_val(r, w, at, text_or(s)) by {
                lemma_text_told(r, w, at, s);
            }
        }
    }
    r
}

verus! {

/// The text of one value without the digits at its end.
spec fn rested(a: Meant) -> Option<Text> {
    match text_of(a) {
        Some(s) => Some(left_of(s)),
        None => None,
    }
}

/// Whether some values are what the meaning's are.
spec fn are_told(vals: Seq<Val>, w: World, at: Scope, bs: Seq<Meant>) -> bool {
    vals.len() == bs.len() && forall|j: int|
        0 <= j < bs.len() ==> told_val(#[trigger] vals[j], w, at, bs[j])
}

/// Whether three conditions hold.
spec fn three_hold(
    w: World,
    at: Scope,
    of: (Predicate, Predicate, Predicate),
    hold: (bool, bool, bool),
) -> bool {
    true_when(w, of.0, at, hold.0) && true_when(w, of.1, at, hold.1) && true_when(
        w,
        of.2,
        at,
        hold.2,
    )
}

} // verus!

/// The text of a value, and the same without the digits at its end.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) ==> told_val(r.0, w, at, text_or(text_of(a)))
            && told_val(r.1, w, at, text_or(rested(a))),
)]
fn text_and_rest(of: &Val) -> (Val, Val) {
    let own = of.plain();
    proof_decl! { let ghost given = own; }
    let text = as_a(own, crate::words::Kind::Str, None);
    proof_decl! { let ghost shown = text; }
    let twin = text.again();
    proof_decl! { let ghost other = twin; }
    let cut = without(twin, "0123456789", false, true);
    proof_decl! { let ghost short = cut; }
    let rest = made_text(cut);
    let text = made_text(text);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) implies told_val(text, w, at, text_or(text_of(a)))
            && told_val(rest, w, at, text_or(rested(a))) by {
            let (v, u) = (text_or(text_of(a)).v, text_or(rested(a)).v);
            lemma_side(*of, w, at, a);
            assert(worth(w, of.term, at, a.v));
            assert(worth(w, given, at, side(a)));
            lemma_text_of(*of, w, at, a);
            assert(worth(w, shown, at, v));
            assert(worth(w, other, at, v));
            assert(super::texted::per_each(true, v, cut_at(false, true, "0123456789"@)) == u) by {
                reveal(cut_at);
            }
            assert(worth(w, short, at, u));
        }
    }
    (text, rest)
}

/// The three signs, and the two texts without an end.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] are_told(r.0@, w, at, signs()),
        forall|w: World, at: Scope| #[trigger] are_told(r.1@, w, at, endless()),
)]
fn named_texts() -> (Vec<Val>, Vec<Val>) {
    let sign = vec![a_text(""), a_text("+"), a_text("-")];
    let named = vec![a_text("Infinity"), a_text("-Infinity")];
    proof! {
        assert forall|w: World, at: Scope| #[trigger] are_told(sign@, w, at, signs()) by {
            assert(told_val(sign@[0], w, at, text_or(Some(""@))));
            assert(told_val(sign@[1], w, at, text_or(Some("+"@))));
            assert(told_val(sign@[2], w, at, text_or(Some("-"@))));
        }
        assert forall|w: World, at: Scope| #[trigger] are_told(named@, w, at, endless()) by {
            assert(told_val(named@[0], w, at, text_or(Some("Infinity"@))));
            assert(told_val(named@[1], w, at, text_or(Some("-Infinity"@))));
        }
    }
    (sign, named)
}

/// The first and not the second, or the third.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, hold: (bool, bool, bool)| #[trigger] three_hold(w, at, (left, bare, infinite), hold)
            ==> true_when(w, r, at, (hold.0 && !hold.1) || hold.2),
)]
fn one_way(left: Predicate, bare: Predicate, infinite: Predicate) -> Predicate {
    let some = not_so(bare);
    proof_decl! { let ghost other = some; }
    let digits = both(left, some);
    proof_decl! { let ghost all = digits; }
    let r = either(digits, infinite);
    proof! {
        assert forall|w: World, at: Scope, hold: (bool, bool, bool)| #[trigger] three_hold(w, at, (left, bare, infinite), hold)
            implies true_when(w, r, at, (hold.0 && !hold.1) || hold.2) by {
            assert(two_hold(w, left, other, at, hold.0, !hold.1));
            assert(two_hold(w, all, infinite, at, hold.0 && !hold.1, hold.2));
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// Whether the text of a value is that of a whole number, as a field's is.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) && !may_be_text(*of) && !may_be_number(*of) ==> forall|w: World, at: Scope, a: Meant|
                #[trigger] told_val(*of, w, at, a) && is_whole(a) is Some ==> true_when(w, r, at, holds(is_whole(a)->0)),
    )]
    fn is_whole_text(&mut self, place: ByteSpan, of: &Val) -> Predicate {
        proof_decl! { let ghost start = *self; }
        let (text, rest) = text_and_rest(of);
        let (sign, named) = named_texts();
        let left = self.one_of(place, &rest, &sign);
        proof_decl! { let ghost first = *self; }
        let bare = self.one_of(place, &text, &sign);
        proof_decl! { let ghost second = *self; }
        let infinite = self.one_of(place, &text, &named);
        proof_decl! { let ghost all = (left, bare, infinite); }
        let r = one_way(left, bare, infinite);
        proof! {
            second.lemma_aside_trans(first, start);
            self.lemma_aside_trans(second, start);
            if cut_free(*self, start) && !may_be_text(*of) && !may_be_number(*of) {
                lemma_cut_free_chain(start, second, *self);
                lemma_cut_free_chain(start, first, second);
                assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) && is_whole(a) is Some
                    implies true_when(w, r, at, holds(is_whole(a)->0)) by {
                    let (s, t) = (text_or(text_of(a)), text_or(rested(a)));
                    assert(are_told(sign@, w, at, signs()) && are_told(named@, w, at, endless()));
                    assert(told_among(rest, sign@, w, at, t, signs()));
                    assert(told_among(text, sign@, w, at, s, signs()));
                    assert(told_among(text, named@, w, at, s, endless()));
                    let hold = (is_among(t, signs()), is_among(s, signs()), is_among(s, endless()));
                    assert(three_hold(w, at, all, hold));
                    lemma_among(rested(a));
                    lemma_field(*of, w, at, a);
                }
            }
        }
        r
    }

    /// `isint(x)`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "isint"@, seq![*x]),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Test(r)),
        decreases *of, 1int,
    )]
    pub(super) fn whole_call(&mut self, of: &Expr, x: &Expr, table: &Table) -> Predicate {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let value = self.value(x, table);
        proof_decl! { let ghost before = *self; }
        proof! { self.lemma_aside_self(); }
        if value.only_text() {
            self.needless(x, "what is no field has one type, whatever it says");
            let r = always(false);
            proof! {
                self.lemma_aside_trans(before, start);
                if cut_free(*self, start) {
                    lemma_cut_free_chain(start, before, *self);
                    assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(value, w, at, a) && is_whole(a) is Some
                        implies true_when(w, r, at, holds(is_whole(a)->0)) by {
                        lemma_no_field(value, w, at, a);
                    }
                    lemma_whole_said(start, *table, *of, seq![*x], value, r);
                }
            }
            return r;
        }
        if value.only_number() && value.whole {
            let r = value.is_single(true);
            proof! {
                if cut_free(*self, start) {
                    assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(value, w, at, a) && is_whole(a) is Some
                        implies true_when(w, r, at, holds(is_whole(a)->0)) by {
                        lemma_no_field(value, w, at, a);
                    }
                    lemma_whole_said(start, *table, *of, seq![*x], value, r);
                }
            }
            return r;
        }
        if value.only_number() || is_too_large_twice(value.term.draft(), value.term.draft()) {
            // `2.5*2` is `5.0` to Splunk, and no whole number: only a row says it. And a field's
            // text is written three times below.
            if value.only_number() {
                self.guess(of.at.span);
                proof! {
                    self.lemma_aside_trans(before, start);
                    before.lemma_aside_cuts(start);
                }
            } else {
                self.session.too_large(of.at.span);
                proof! {
                    self.lemma_aside_large(before);
                    self.lemma_aside_trans(before, start);
                }
            }
            let args = vec![Argument::Of(value.plain())];
            return self.unsure(Boxed::new("isint", Why::Unsupported, args));
        }
        if value.textual() || value.numeric() {
            self.guess(of.at.span);
        }
        proof_decl! { let ghost guessed = *self; }
        let r = self.is_whole_text(of.at.span, &value);
        proof! {
            guessed.lemma_aside_trans(before, start);
            self.lemma_aside_trans(guessed, start);
            before.lemma_aside_cuts(start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, guessed, *self);
                lemma_cut_free_chain(start, before, guessed);
                lemma_whole_said(start, *table, *of, seq![*x], value, r);
            }
        }
        r
    }
}
