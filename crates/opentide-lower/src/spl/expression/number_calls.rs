//! The calls of functions of numbers that are proved: `tonumber`, `round`, `abs`, `floor`,
//! `ceil`, the logarithms, `sqrt`, the angles and `pi`.
use super::Val;
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller, lemma_argument_taken};
use super::numbered::{Of, angle, log_of, of_one, pi, round_of};
#[cfg(verus_keep_ghost)]
use super::numbers_said::{
    is_number_call, lemma_angle_given, lemma_log_given, lemma_number_given, lemma_number_itself,
    lemma_number_said, lemma_one_given, lemma_one_said, lemma_round_given, read_as,
};
#[cfg(verus_keep_ghost)]
use super::reach::{in_64, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::lemma_value_said_stays;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, may_be_number, may_be_text, side};
use super::text_calls::place;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, asked, cut_free, lemma_cut_free_chain, made_said, told_covered, told_made,
    told_val, types_of,
};
use crate::cast::as_a;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::numbers::given;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::Checked;
use crate::spl::plain::Expr;
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Says;
use crate::spl::table::{Kind, Table, whole};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, work};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// What a function of one number does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum How {
    /// `tonumber`.
    Number,
    /// `round`, to so many digits.
    Round(u32),
    /// One that the module has too.
    One(Of),
    /// `log`, to a base.
    Log(i64),
}

/// The function of one number without an option that a name is.
#[verus_spec(r =>
    ensures
        r matches Some(of) ==> forall|args: Seq<Expr>| args.len() == 1 ==> #[trigger] How::One(of).names(name@, args),
        r is None ==> forall|of: Of, args: Seq<Expr>| !#[trigger] How::One(of).names(name@, args),
)]
fn one_of_these(name: &str) -> Option<Of> {
    if name == "abs" {
        Some(Of::Size)
    } else if name == "floor" {
        Some(Of::Down)
    } else if name == "ceil" || name == "ceiling" {
        Some(Of::Up)
    } else if name == "sqrt" {
        Some(Of::Root)
    } else if name == "ln" {
        Some(Of::Natural)
    } else if name == "sin" {
        Some(Of::Sin)
    } else if name == "cos" {
        Some(Of::Cos)
    } else if name == "tan" {
        Some(Of::Tan)
    } else if name == "asin" {
        Some(Of::Asin)
    } else if name == "acos" {
        Some(Of::Acos)
    } else if name == "atan" {
        Some(Of::Atan)
    } else {
        None
    }
}

/// Whether `round` to so many digits is proved.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no contract for `contains`"
)]
#[verus_spec(r => ensures r == (0 <= n <= 18))]
fn is_few(n: i64) -> bool {
    0 <= n && n <= 18
}

/// So many digits.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "no more than 18"
)]
#[verus_spec(r =>
    requires
        0 <= n <= 18,
    ensures
        r == n,
)]
fn few(n: i64) -> u32 {
    n as u32
}

/// What a function of one number does, by its name and what is written.
#[verus_spec(r =>
    ensures
        r matches Some(how) ==> how.names(name@, args@) && args@.len() > 0,
        r is None && is_number_call(name@, args@) ==> name@ == "atan2"@ && args@.len() == 2 || name@ == "pi"@ && args@.len() == 0 || super::numbers_said::of_bits(name@) && args@.len() == 2,
)]
pub(super) fn how_of(name: &str, args: &[Expr]) -> Option<How> {
    if name == "round" && args.len() == 2 {
        return match place(&args[1]) {
            Some(n) if is_few(n) => Some(How::Round(few(n))),
            _ => {
                proof! { letters!["round" "log" "atan2" "pi"]; }
                None
            }
        };
    }
    if name == "log" && args.len() == 2 {
        return match place(&args[1]) {
            Some(n) if n > 1 => Some(How::Log(n)),
            _ => {
                proof! { letters!["round" "log" "atan2" "pi"]; }
                None
            }
        };
    }
    if args.len() != 1 {
        return None;
    }
    if name == "tonumber" {
        return Some(How::Number);
    }
    if name == "round" {
        return Some(How::Round(0));
    }
    if name == "log" {
        return Some(How::Log(10));
    }
    let found = one_of_these(name);
    proof! {
        if found is None {
                assert(!How::One(Of::Size).names(name@, args@));
                assert(!How::One(Of::Down).names(name@, args@));
                assert(!How::One(Of::Up).names(name@, args@));
                assert(!How::One(Of::Root).names(name@, args@));
                assert(!How::One(Of::Natural).names(name@, args@));
                assert(!How::One(Of::Sin).names(name@, args@));
                assert(!How::One(Of::Cos).names(name@, args@));
                assert(!How::One(Of::Tan).names(name@, args@));
                assert(!How::One(Of::Asin).names(name@, args@));
                assert(!How::One(Of::Acos).names(name@, args@));
                assert(!How::One(Of::Atan).names(name@, args@));
        }
    }
    Some(How::One(found?))
}

verus! {

/// Whether only a row says how a function reads a value: a text that is written or made is no
/// number to it, but to `tonumber`, for which a number that is computed keeps its type and a
/// field's text is read.
pub(super) open spec fn by_row(how: How, x: Val) -> bool {
    if how is Number {
        x.types.field && may_be_number(x)
    } else {
        may_be_text(x)
    }
}

/// The value that a term is worth, as the meaning's function gives it.
spec fn is_given(how: How, x: Val, r: Term) -> bool {
    forall|w: World, at: Scope, a: Meant| #[trigger]
        told_val(x, w, at, a) && in_64(a) && how.reached(a) ==> plainly(r.formal()) && worth(
            w,
            r,
            at,
            how.gives(a)->0.v,
        )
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

/// `tonumber`: a number is itself, and of all else the text is read.
#[verus_spec(r =>
    ensures
        !by_row(How::Number, *x) ==> is_given(How::Number, *x, r),
)]
fn number_term(x: &Val) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    if x.only_number() && !x.list {
        proof! {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a) && How::Number.reached(a)
                implies plainly(own.formal()) && worth(w, own, at, How::Number.gives(a)->0.v) by {
                lemma_plain_side(*x, text, w, at, a);
                lemma_number_itself(*x, w, at, a);
            }
        }
        return own;
    }
    let read = if x.types.field {
        as_a(own, crate::words::Kind::Str, None)
    } else {
        own
    };
    proof_decl! { let ghost given = read; }
    let one = whole(1);
    proof_decl! { let ghost once = one; }
    let r = work(Work::Multiply, read, one);
    proof! {
        if !by_row(How::Number, *x) {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a) && How::Number.reached(a)
                implies worth(w, r, at, How::Number.gives(a)->0.v) by {
                lemma_plain_side(*x, text, w, at, a);
                lemma_number_given(*x, w, at, a);
                assert(two_worth(w, given, once, at, read_as(*x, side(a)), Value::Int(1)));
            }
        }
    }
    r
}

/// `round`.
#[verus_spec(r =>
    requires
        digits <= 18,
    ensures
        plainly(r.formal()),
        !may_be_text(*x) ==> is_given(How::Round(digits), *x, r),
)]
fn round_term(x: &Val, digits: u32) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let r = round_of(own, digits);
    proof! {
        if !may_be_text(*x) {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a) && How::Round(digits).reached(a)
                implies worth(w, r, at, How::Round(digits).gives(a)->0.v) by {
                lemma_plain_side(*x, text, w, at, a);
                lemma_round_given(digits, *x, w, at, a);
            }
        }
    }
    r
}

/// A function that the module has too.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        !may_be_text(*x) ==> is_given(How::One(of), *x, r),
)]
fn one_term(x: &Val, of: Of) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let r = of_one(of, own);
    proof! {
        if !may_be_text(*x) {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a) && How::One(of).reached(a)
                implies worth(w, r, at, How::One(of).gives(a)->0.v) by {
                lemma_plain_side(*x, text, w, at, a);
                lemma_one_given(of, *x, w, at, a);
            }
        }
    }
    r
}

/// `log`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        !may_be_text(*x) ==> is_given(How::Log(base), *x, r),
)]
fn log_term(x: &Val, base: i64) -> Term {
    let own = x.plain();
    proof_decl! { let ghost text = own; }
    let r = log_of(own, base);
    proof! {
        if !may_be_text(*x) {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*x, w, at, a) && in_64(a) && How::Log(base).reached(a)
                implies worth(w, r, at, How::Log(base).gives(a)->0.v) by {
                lemma_plain_side(*x, text, w, at, a);
                lemma_log_given(base, *x, w, at, a);
            }
        }
    }
    r
}

/// What a function of one number gives of a value, as a term.
#[verus_spec(r =>
    requires
        how matches How::Round(digits) ==> digits <= 18,
    ensures
        !by_row(how, *x) ==> is_given(how, *x, r),
)]
fn term_of(how: How, x: &Val) -> Term {
    match how {
        How::Number => number_term(x),
        How::Round(digits) => round_term(x, digits),
        How::One(of) => one_term(x, of),
        How::Log(base) => log_term(x, base),
    }
}

/// A number that a function computes.
#[verus_spec(r =>
    ensures
        r.term == term,
        r.kind is Num,
        !r.list,
        r.types == types_of(Kind::Num),
        r.whole_of is None,
        r.check.says() == Checked::Num,
)]
pub(super) fn as_number(term: Term, whole: bool) -> Val {
    let made = Val::made(term, Kind::Num);
    Val {
        term: made.term,
        kind: made.kind,
        list: false,
        types: made.types,
        check: made.check,
        whole,
        whole_of: None,
    }
}

/// Whether only whole numbers come of it.
#[verus_verify]
fn gives_whole(how: How, x: &Val) -> bool {
    match how {
        How::Number => x.whole && x.only_number(),
        How::Round(digits) => digits == 0,
        How::One(Of::Size) => x.whole,
        How::One(Of::Down | Of::Up) => true,
        How::One(_) | How::Log(_) => false,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// Nothing is said of a value of which only a row says how it is read.
    #[verus_spec(
        ensures
            final(self).stays_but_aside(*old(self)),
            by_row ==> !cut_free(*final(self), *old(self)),
            !by_row ==> *final(self) == *old(self),
    )]
    pub(super) fn guess_where(&mut self, by_row: bool, of: &Expr) {
        proof! { old(self).lemma_aside_self(); }
        if by_row {
            self.guess(of.at.span);
        }
    }

    /// A call of a function of one number.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(name, args) && how.names(name@, args@) && args@.len() > 0 && args@[0] == *x,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn number_call(&mut self, of: &Expr, how: How, x: &Expr, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let value = self.value(x, table);
        proof_decl! { let ghost before = *self; }
        // A text that is written or made is no number to these, and a field's is one where it
        // reads as one. To `tonumber` a number keeps its type.
        let unsure = if matches!(how, How::Number) {
            value.types.field && value.numeric()
        } else {
            value.textual()
        };
        self.guess_where(unsure, of);
        proof_decl! { let ghost guessed = *self; }
        if matches!(how, How::One(Of::Root | Of::Natural) | How::Log(_)) {
            self.digits();
        }
        let r = as_number(term_of(how, &value), gives_whole(how, &value));
        proof! {
            before.lemma_aside_self();
            guessed.lemma_aside_self();
            guessed.lemma_aside_trans(before, start);
            self.lemma_aside_trans(guessed, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, before, guessed);
                lemma_one_said(start, *table, *of, how, called_as(*of), value, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }

    /// `atan2(y, x)`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "atan2"@, seq![*y, *x]),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn angle_call(&mut self, of: &Expr, y: &Expr, x: &Expr, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! {
            lemma_argument_smaller(*of, 0);
            lemma_argument_smaller(*of, 1);
        }
        let up = self.value(y, table);
        proof_decl! { let ghost first = *self; }
        let along = self.value(x, table);
        proof_decl! { let ghost second = *self; }
        self.guess_where(up.textual() || along.textual(), of);
        proof_decl! { let ghost guessed = *self; }
        let (rise, run) = (up.plain(), along.plain());
        proof_decl! { let ghost (one, other) = (rise, run); }
        let r = as_number(angle(rise, run), false);
        proof! {
            second.lemma_aside_trans(first, start);
            guessed.lemma_aside_trans(second, start);
            if cut_free(guessed, start) {
                lemma_cut_free_chain(start, second, guessed);
                lemma_cut_free_chain(start, first, second);
                lemma_value_said_stays(first, start, *table, *x, along);
                let args = seq![*y, *x];
                lemma_angle_worth(start, *table, *of, args, (up, along), (one, other), r);
                lemma_number_said(start, *table, *of, ("atan2"@, args), r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

verus! {

/// What `atan2` of two terms is worth is what the meaning gives.
#[verifier::spinoff_prover]
proof fn lemma_angle_worth(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    vals: (Val, Val),
    terms: (Term, Term),
    r: Val,
)
    requires
        calls_it(of, "atan2"@, args),
        args.len() == 2,
        super::value_said(me, table, args[0], vals.0),
        super::value_said(me, table, args[1], vals.1),
        !may_be_text(vals.0),
        !may_be_text(vals.1),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, vals.0.term, at, v) ==> worth(
                w,
                terms.0,
                at,
                super::as_tested(vals.0.kind, v),
            ),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, vals.1.term, at, v) ==> worth(
                w,
                terms.1,
                at,
                super::as_tested(vals.1.kind, v),
            ),
        forall|w: World, at: Scope, a: Value, b: Value| #[trigger]
            two_worth(w, terms.0, terms.1, at, a, b) ==> worth(
                w,
                r.term,
                at,
                super::numbered::angle_of(a, b),
            ),
    ensures
        told_covered(table.layout(me.elements()), of) ==> super::numbers_said::is_worth_given(
            me,
            table,
            of,
            ("atan2"@, args),
            r,
        ),
{
    hide(given);
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "atan2"@, args, 0);
        lemma_argument_taken(cols, of, "atan2"@, args, 1);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies ({
            let made = given("atan2"@, args.map_values(|e: Expr| told_made(on, e)), args);
            made is Some && super::numbers_said::is_numeric(made->0) && plainly(r.term.formal())
                && worth(w, r.term, at, made->0.v)
        }) by {
            let values = args.map_values(|e: Expr| told_made(on, e));
            let (p, q) = (told_made(on, args[0]), told_made(on, args[1]));
            assert(values[0] == p && values[1] == q);
            lemma_reach_part(on, of, 0);
            lemma_reach_part(on, of, 1);
            assert(told_val(vals.0, w, at, p) && told_val(vals.1, w, at, q));
            lemma_plain_side(vals.0, terms.0, w, at, p);
            lemma_plain_side(vals.1, terms.1, w, at, q);
            lemma_angle_given(vals.0, vals.1, w, at, p, q);
            assert(two_worth(w, terms.0, terms.1, at, side(p), side(q)));
            super::numbers_said::lemma_two_given(values, args);
        }
    }
}

/// The name and the arguments of a call.
spec fn called_as(of: Expr) -> (Text, Seq<Expr>) {
    match of.says {
        Says::Call(name, args) => (name@, args@),
        _ => arbitrary(),
    }
}

} // verus!

/// `pi()`.
#[verus_spec(r =>
    requires
        calls_it(*of, "pi"@, Seq::empty()),
    ensures
        forall|me: Lowering, table: Table| #[trigger] made_said(me, table, *of, Made::Value(r)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract names the expression")
)]
pub(super) fn pi_value(of: &Expr) -> Val {
    let r = as_number(pi(), false);
    proof! {
        let args = Seq::<Expr>::empty();
        super::numbers_said::lemma_pi_given(args.map_values(|e: Expr| arbitrary::<Meant>()), args);
        assert forall|me: Lowering, table: Table| #[trigger] made_said(me, table, *of, Made::Value(r)) by {
            assert forall|on: On, w: World, at: Scope| #[trigger] asked(me, table, on, w, at) && told_reach(on, *of) implies ({
                let made = given("pi"@, args.map_values(|e: Expr| told_made(on, e)), args);
                made is Some && super::numbers_said::is_numeric(made->0) && plainly(r.term.formal()) && worth(w, r.term, at, made->0.v)
            }) by {
                super::numbers_said::lemma_pi_given(args.map_values(|e: Expr| told_made(on, e)), args);
            }
            lemma_number_said(me, table, *of, ("pi"@, args), r);
        }
    }
    r
}
