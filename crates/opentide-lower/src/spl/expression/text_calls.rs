//! The calls of functions of texts that are proved: `lower`, `upper`, `len`, `trim` and its
//! two halves, `substr`, the digests and `tostring`.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller, lemma_argument_taken};
#[cfg(verus_keep_ghost)]
use super::reach::in_64;
#[cfg(verus_keep_ghost)]
use super::said::lemma_value_said_stays;
use super::sides::weighed;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side, told_both};
#[cfg(verus_keep_ghost)]
use super::texted::{cut_at, in_order, per_each, piece_of};
use super::texted::{digest_of, in_letters, length_of, piece, without};
#[cfg(verus_keep_ghost)]
use super::texts_said::{
    is_text_call, lemma_at_least, lemma_digest_worth, lemma_ends_worth, lemma_length_worth,
    lemma_letters_worth, lemma_none_at_least, lemma_none_without, lemma_only_shown,
    lemma_part_worth, lemma_shown_worth, lemma_text_said, lemma_text_side, lemma_without,
    names_digest, place_written,
};
use super::{Made, Val, told_text};
#[cfg(verus_keep_ghost)]
use super::{
    Meant, compare_holds, cut_free, lemma_cut_free_chain, made_said, told_covered, told_val,
    types_of,
};
use crate::called::join;
#[cfg(verus_keep_ghost)]
use crate::called::{per_text, together};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{self, text_given};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, digits_written};
use crate::spl::plain::{Expr, Says, Sign};
use crate::spl::table::{Kind, Table, whole};
use crate::texts::number::{Number, number};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, true_when, worth};
use crate::worked::{Work, first_there, only_where, work};
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// What a function of texts does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum How<'a> {
    /// `len`.
    Length,
    /// `upper`, else `lower`.
    Letters(bool),
    /// A digest, by its name.
    Digest(&'a str),
    /// `trim`: at the start, at the end, and of which characters.
    Ends(bool, bool, &'a str),
    /// `substr`: from which place, and how many.
    Part(i64, Option<i64>),
    /// `tostring`.
    Shown,
}

/// The whole number that is written as digits.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> digits_written(*of) == Some(n as int),
        r is None ==> digits_written(*of) is None,
)]
fn digits(of: &Expr) -> Option<i64> {
    let Says::Number(text) = &of.says else {
        return None;
    };
    match number(text) {
        Some(Number::Whole(n)) => Some(n),
        _ => None,
    }
}

/// The whole number that is written as a place or a length.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> place_written(*of) == Some(n as int),
        r is None ==> place_written(*of) is None,
)]
pub(super) fn place(of: &Expr) -> Option<i64> {
    let (n, minus) = match &of.says {
        Says::Minus(inner) => (digits(inner)?, true),
        _ => (digits(of)?, false),
    };
    if n == i64::MIN {
        return None;
    }
    Some(if minus { -n } else { n })
}

/// What a function of texts does, by its name and what is written; none of `tostring`.
#[verus_spec(r =>
    ensures
        r matches Some(how) ==> how.names(name@, args@),
        r is None ==> !is_text_call(name@, args@),
)]
pub(super) fn how_of<'a>(name: &'a str, args: &'a [Expr]) -> Option<How<'a>> {
    proof! {
        letters!["len" "length" "lower" "ltrim" "md5" "rtrim" "sha1" "sha256" "sha512" "substr"
            "tostring" "trim" "upper"];
    }
    if name == "substr" {
        if args.len() == 2 {
            let start = place(&args[1])?;
            return Some(How::Part(start, None));
        }
        if args.len() == 3 {
            let start = place(&args[1])?;
            let many = place(&args[2])?;
            return Some(How::Part(start, Some(many)));
        }
        return None;
    }
    if name == "trim" || name == "ltrim" || name == "rtrim" {
        let (start, end) = (name != "rtrim", name != "ltrim");
        if args.len() == 1 {
            return Some(How::Ends(start, end, " \t"));
        }
        if args.len() == 2 {
            return match &args[1].says {
                Says::Text(chars) => Some(How::Ends(start, end, chars.as_str())),
                _ => None,
            };
        }
        return None;
    }
    if args.len() != 1 {
        return None;
    }
    if name == "len" || name == "length" {
        Some(How::Length)
    } else if name == "lower" {
        Some(How::Letters(false))
    } else if name == "upper" {
        Some(How::Letters(true))
    } else if name == "md5" || name == "sha1" || name == "sha256" || name == "sha512" {
        Some(How::Digest(name))
    } else {
        None
    }
}

/// Whether a length is one below 0.
#[verus_spec(r => ensures r == (many matches Some(n) && n < 0))]
fn below_none(many: Option<i64>) -> bool {
    match many {
        Some(n) => n < 0,
        None => false,
    }
}

verus! {

/// Whether a value has a text of so many characters.
pub(super) open spec fn is_long(a: Meant, least: int) -> bool {
    text_given(a) matches Some(s) && s.len() >= least
}

/// The place that a start is in a text, from 0.
pub(super) open spec fn place_in(a: Meant, start: int) -> Value {
    if start > 0 {
        Value::Int(start - 1)
    } else if start == 0 {
        Value::Int(0)
    } else {
        match text_given(a) {
            Some(s) => Value::Int(s.len() + start),
            None => Value::Missing,
        }
    }
}

/// What is cut from there.
pub(super) open spec fn cut_from(a: Meant, start: int, many: Option<i64>) -> Value {
    match (text_given(a), place_in(a, start)) {
        (Some(_), Value::Int(p)) => piece_of(side(a), p, many),
        _ => Value::Missing,
    }
}

/// What a text has at least, for a start to be in it.
pub(super) open spec fn least_of(start: int) -> int {
    if start > 0 {
        start - 1
    } else {
        -start
    }
}

} // verus!

/// Whether a value is a text of at least so many characters.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> true_when(w, r, at, is_long(a, least as int)),
)]
fn long_enough(x: &Val, least: i64) -> Predicate {
    let length = Val::made(length_term(x), Kind::Num);
    let given = Val::whole(least);
    let r = weighed(Sign::Ge, &length, &given);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies true_when(w, r, at, is_long(a, least as int)) by {
            let n = calls::texts::length_of(a);
            let k = Meant { v: Value::Int(least as int), ty: Ty::Num };
            lemma_length_worth(*x, w, at, a);
            assert(worth(w, length.term, at, n.v));
            lemma_whole_told(length, w, at, n);
            lemma_whole_told(given, w, at, k);
            assert(told_both(length, given, w, at, n, k));
            if let Some(s) = text_given(a) {
                lemma_at_least(s.len() as int, least as int);
            } else {
                lemma_none_at_least(least as int);
            }
        }
    }
    r
}

/// The place that a start is, from 1, or from the end.
#[verus_spec(r =>
    requires
        start > i64::MIN,
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, place_in(a, start as int)),
)]
fn place_term(x: &Val, start: i64) -> Term {
    if start >= 0 {
        return whole(if start == 0 { 0 } else { start - 1 });
    }
    let length = length_term(x);
    proof_decl! { let ghost long = length; }
    let back = whole(-start);
    proof_decl! { let ghost less = back; }
    let r = work(Work::Subtract, length, back);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies worth(w, r, at, place_in(a, start as int)) by {
            let n = calls::texts::length_of(a).v;
            lemma_length_worth(*x, w, at, a);
            assert(two_worth(w, long, less, at, n, Value::Int(-start as int)));
            if let Some(s) = text_given(a) {
                lemma_without(s.len() as int, -start as int);
            } else {
                lemma_none_without(-start as int);
            }
        }
    }
    r
}

/// The part from there.
#[verus_spec(r =>
    requires
        start > i64::MIN,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, cut_from(a, start as int, many)),
)]
fn cut_term(x: &Val, start: i64, many: Option<i64>) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let from = place_term(x, start);
    proof_decl! { let ghost first = from; }
    let r = piece(own, from, many);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies worth(w, r, at, cut_from(a, start as int, many)) by {
            lemma_plain_side(*x, text, w, at, a);
            lemma_length_worth(*x, w, at, a);
            lemma_text_side(*x, w, at, a);
            assert(worth(w, first, at, place_in(a, start as int)));
        }
    }
    r
}

/// `substr`: where the place is in the text, or right after it.
#[verus_spec(r =>
    requires
        start > i64::MIN,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, How::Part(start, many).gives(a).v),
)]
fn part(x: &Val, start: i64, many: Option<i64>) -> Term {
    if below_none(many) {
        let nothing = Constant::Missing;
        let r = Term::constant(nothing);
        proof! {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
                implies worth(w, r, at, How::Part(start, many).gives(a).v) by {
                reveal(How::gives);
            lemma_constant_worth(w, nothing, r, at);
            }
        }
        return r;
    }
    let enough = long_enough(x, if start > 0 { start - 1 } else { -start });
    proof_decl! { let ghost when = enough; }
    let then = cut_term(x, start, many);
    proof_decl! { let ghost cut = then; }
    let r = only_where(enough, then);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies worth(w, r, at, How::Part(start, many).gives(a).v) by {
            let holds = is_long(a, least_of(start as int));
            let v = cut_from(a, start as int, many);
            assert(one_case(w, when, cut, at, holds, v));
            reveal(How::gives);
            lemma_part_is(*x, w, at, a, start as int, many);
        }
    }
    r
}

verus! {

/// What the two make is what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_part_is(x: Val, w: World, at: Scope, a: Meant, start: int, many: Option<i64>)
    requires
        told_val(x, w, at, a),
        many matches Some(n) ==> n >= 0,
    ensures
        (if is_long(a, least_of(start)) {
            cut_from(a, start, many)
        } else {
            Value::Missing
        }) == calls::texts::substring(
            a,
            start,
            match many {
                Some(n) => Some(n as int),
                None => None,
            },
        ).v,
{
    if let Some(s) = text_given(a) {
        lemma_part_worth(x, w, at, a, start, many, s);
    }
}

/// The term of a side is worth it.
proof fn lemma_plain_side(x: Val, own: Term, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        forall|v: Value| #[trigger]
            worth(w, x.term, at, v) ==> worth(w, own, at, super::as_tested(x.kind, v)),
    ensures
        worth(w, own, at, side(a)),
{
    lemma_side(x, w, at, a);
    assert(worth(w, x.term, at, a.v));
}

} // verus!

verus! {

/// The name and the arguments of a call.
spec fn called_as(of: Expr) -> (Text, Seq<Expr>) {
    match of.says {
        Says::Call(name, args) => (name@, args@),
        _ => arbitrary(),
    }
}

/// A whole number, or none, is told where a term is worth it.
proof fn lemma_whole_told(of: Val, w: World, at: Scope, m: Meant)
    requires
        plainly(of.term.formal()),
        worth(w, of.term, at, m.v),
        of.kind is Num,
        of.types.num,
        of.whole_of is None || m.v == Value::Int(of.whole_of->0 as int),
        m.ty is Num,
        m.v is Int || m.v is Missing,
    ensures
        told_val(of, w, at, m),
{
    assert(listed(m.v) == seq![m.v]);
}

} // verus!

/// `tostring`: a list is one text, with a space between its values, and nothing is `Null`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            ==> worth(w, r, at, How::Shown.gives(a).v),
)]
fn shown(x: &Val) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let space = told_text(" ");
    proof_decl! { let ghost between = space; }
    let one = if x.list {
        join(own, space)
    } else {
        as_a(own, crate::words::Kind::Str, None)
    };
    proof_decl! { let ghost read = one; }
    let null = told_text("Null");
    proof_decl! { let ghost other = null; }
    let r = first_there(one, null);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a)
            implies worth(w, r, at, How::Shown.gives(a).v) by {
            lemma_side(*x, w, at, a);
            assert(worth(w, x.term, at, a.v));
            assert(worth(w, text, at, side(a)));
            assert(worth(w, between, at, Value::Str(" "@)));
            assert(worth(w, other, at, Value::Str("Null"@)));
            reveal(How::gives);
            lemma_shown_worth(*x, w, at, a);
            let v = if x.list {
                per_text(Value::Str(" "@), |by: Text| together(listed(side(a)), by))
            } else {
                as_kind(side(a), crate::words::Kind::Str, None)
            };
            assert(worth(w, read, at, v));
            assert(two_worth(w, read, other, at, v, Value::Str("Null"@)));
        }
    }
    r
}

/// `len`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, How::Length.gives(a).v) && How::Length.gives(a) == calls::texts::length_of(a),
)]
fn length_term(x: &Val) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let r = length_of(own);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies worth(w, r, at, How::Length.gives(a).v) && How::Length.gives(a) == calls::texts::length_of(a) by {
            lemma_plain_side(*x, text, w, at, a);
            lemma_text_side(*x, w, at, a);
            reveal(How::gives);
            lemma_length_worth(*x, w, at, a);
        }
    }
    r
}

/// `lower` and `upper`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, How::Letters(upper).gives(a).v),
)]
fn letters_term(x: &Val, upper: bool) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let r = in_letters(own, upper);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies worth(w, r, at, How::Letters(upper).gives(a).v) by {
            lemma_plain_side(*x, text, w, at, a);
            lemma_text_side(*x, w, at, a);
            reveal(How::gives);
            lemma_letters_worth(*x, w, at, a, upper);
        }
    }
    r
}

/// A digest.
#[verus_spec(r =>
    requires
        names_digest(name@),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, How::Digest(name).gives(a).v),
)]
fn digest_term(x: &Val, name: &str) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let r = digest_of(own, name);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies worth(w, r, at, How::Digest(name).gives(a).v) by {
            lemma_plain_side(*x, text, w, at, a);
            lemma_text_side(*x, w, at, a);
            reveal(How::gives);
            lemma_digest_worth(*x, w, at, a, name@);
        }
    }
    r
}

verus! {

/// The ends of a side are cut as the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_ends_are(x: Val, start: bool, end: bool, chars: &str, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
    ensures
        in_order(side(a)),
        per_each(true, side(a), cut_at(start, end, chars@)) == How::Ends(start, end, chars).gives(
            a,
        ).v,
{
    hide(per_each);
    hide(calls::texts::trimmed);
    reveal(How::gives);
    lemma_text_side(x, w, at, a);
    lemma_ends_worth(x, w, at, a, start, end, chars@);
}

} // verus!

/// `trim`, `ltrim` and `rtrim`.
#[verus_spec(r =>
    requires
        start || end,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, How::Ends(start, end, chars).gives(a).v),
)]
fn ends_term(x: &Val, chars: &str, start: bool, end: bool) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let r = without(own, chars, start, end);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            implies worth(w, r, at, How::Ends(start, end, chars).gives(a).v) by {
            lemma_plain_side(*x, text, w, at, a);
            lemma_ends_are(*x, start, end, chars, w, at, a);
        }
    }
    r
}

/// What a function of texts gives of a value, as a term.
#[verus_spec(r =>
    requires
        how matches How::Digest(of) ==> names_digest(of@),
        how matches How::Ends(start, end, _) ==> start || end,
        how matches How::Part(start, _) ==> start > i64::MIN,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a)
            ==> worth(w, r, at, how.gives(a).v),
)]
fn term_of(how: How<'_>, x: &Val) -> Term {
    match how {
        How::Length => length_term(x),
        How::Letters(upper) => letters_term(x, upper),
        How::Digest(of) => digest_term(x, of),
        How::Ends(start, end, chars) => ends_term(x, chars, start, end),
        How::Part(start, many) => part(x, start, many),
        How::Shown => shown(x),
    }
}

/// A value of the column that a function of texts makes.
#[verus_spec(r =>
    ensures
        r.term == term,
        r.kind == how.holds(),
        r.list == (how.of_each() && x.list),
        r.types == types_of(r.kind),
        r.whole_of is None,
        r.check.says() == how.checks(),
)]
fn as_made(how: How<'_>, x: &Val, term: Term) -> Val {
    let length = matches!(how, How::Length);
    let made = Val::made(term, if length { Kind::Num } else { Kind::Str });
    Val {
        term: made.term,
        kind: made.kind,
        list: matches!(how, How::Letters(_) | How::Ends(..)) && x.list,
        types: made.types,
        check: made.check,
        whole: length,
        whole_of: None,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// A call of a function of texts.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(name, args) && how.names(name@, args@) && args@.len() > 0 && args@[0] == *x,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn text_call(&mut self, of: &Expr, how: How<'_>, x: &Expr, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! {
            lemma_argument_smaller(*of, 0);
            letters!["trim" "ltrim" "rtrim"];
            old(self).lemma_aside_self();
        }
        let fewer = match how {
            How::Part(_, many) => below_none(many),
            _ => false,
        };
        if fewer {
            self.needless(x, "a negative length gives null, whatever the text is");
        }
        proof_decl! { let ghost before = *self; }
        let value = self.value(x, table);
        proof_decl! { let ghost after = *self; }
        let r = as_made(how, &value, term_of(how, &value));
        proof! {
            after.lemma_aside_trans(before, start);
            if cut_free(after, start) {
                lemma_cut_free_chain(start, before, after);
                lemma_value_said_stays(before, start, *table, *x, value);
                lemma_text_said(start, *table, *of, how, called_as(*of), value, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }

    /// `tostring(x)`, but for a condition, of which nothing is claimed.
    #[verus_spec(r =>
        requires
            calls_it(*of, "tostring"@, seq![*x]),
        ensures
            final(self).stays_but_aside(*old(self)),
            r matches Some(r) ==> cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
            r is None && cut_free(*final(self), *old(self)) ==> forall|r: Made| #[trigger] made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn shown_call(&mut self, of: &Expr, x: &Expr, table: &Table) -> Option<Val> {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let made = self.made(x, table);
        proof_decl! { let ghost after = *self; }
        let Made::Value(value) = made else {
            proof! {
                let cols = table.layout(start.elements());
                if cut_free(*self, start) && told_covered(cols, *of) {
                    lemma_argument_taken(cols, *of, "tostring"@, seq![*x], 0);
                    lemma_only_shown(seq![*x]);
                }
            }
            return None;
        };
        let r = as_made(How::Shown, &value, term_of(How::Shown, &value));
        proof! {
            if cut_free(after, start) {
                let cols = table.layout(start.elements());
                if told_covered(cols, *of) {
                    lemma_argument_taken(cols, *of, "tostring"@, seq![*x], 0);
                    lemma_only_shown(seq![*x]);
                    lemma_text_said(start, *table, *of, How::Shown, ("tostring"@, seq![*x]), value, r);
                }
            }
        }
        Some(self.if_not_too_large(of, r, table))
    }
}
