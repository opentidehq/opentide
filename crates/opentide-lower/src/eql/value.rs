//! The literals of EQL, as what each stands for beside a field of a type.
//!
//! What is proved: a literal is read beside a field as `indexed::beside` says. Which
//! number, date, address or version a text is, `texts` defines and proves.

#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{java_text, signed, type_of_written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::int_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
use std::iter::Peekable;
use std::str::Chars;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    globbed_in_lines, has_wildcard, in_lucene, like_shape, not_folded,
};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::indexed::{
    self, Stands, Written, all_stand, beside, boolean_in, date_in, is_address, is_dated,
    is_version, itself, moved, moves_in, network_beside, number_in, some, stands, text_of, time_in,
    when,
};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, says_function, says_term, terms_say};
use crate::texts::address::{addressed, is_odd_address};
use crate::texts::number::{Number, double, in_versions, number as text_number};
#[cfg(verus_keep_ghost)]
use crate::texts::time::steps;
use crate::texts::time::{Date, Moves, date, dated, moves};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_worth, lemma_known, lemma_moved_gives, moves as moves_to, value_in, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, fold, regex_matches};

/// A literal the query writes.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Literal {
    /// `null`.
    Null,
    /// A text.
    Text(String),
    /// A whole number.
    Int(i64),
    /// Any other number, and the text Java gives it.
    Real(f64, String),
    /// `true` or `false`.
    Bool(bool),
}

impl Literal {
    /// Whether both are numbers, or both of another kind: Java puts no others in an order.
    #[verus_spec(r => ensures r == of_a_kind(self.means(), other.means()))]
    pub const fn is_like(&self, other: &Self) -> bool {
        matches!(
            (self, other),
            (Self::Int(_) | Self::Real(..), Self::Int(_) | Self::Real(..))
                | (Self::Text(_), Self::Text(_))
                | (Self::Bool(_), Self::Bool(_))
                | (Self::Null, Self::Null)
        )
    }

    /// Whether it is the number 0, with either sign.
    #[verus_spec(r => ensures r == is_nought(self.means()))]
    pub fn is_zero(&self) -> bool {
        match self {
            Self::Int(n) => *n == 0,
            Self::Real(x, _) => {
                let bits = x.to_bits();
                bits == 0 || bits == MINUS
            }
            _ => false,
        }
    }

    /// Whether it is a number above 0.
    #[verus_spec(r => ensures r == is_above_nought(self.means()))]
    pub fn is_above_zero(&self) -> bool {
        match self {
            Self::Int(n) => *n > 0,
            // Up to infinity, which is above every number.
            Self::Real(x, _) => {
                let bits = x.to_bits();
                0 < bits && bits <= 0x7ff0_0000_0000_0000
            }
            _ => false,
        }
    }

    /// The number with the other sign, where there is one.
    #[verus_spec(r =>
        ensures
            match r {
                Some(of) => (self is Int || self is Real) && (of is Int <==> self is Int) && (
                self matches Self::Real(x, _) ==> x.is_finite_spec() ==> signed(
                    true,
                    Some(self.means()),
                ) == Some(of.means()) && (of matches Self::Real(y, _) && y.is_finite_spec()))
                    && (self is Int ==> signed(true, Some(self.means())) == Some(of.means())),
                None => !(self is Int || self is Real) || self == Self::Int(i64::MIN),
            },
    )]
    pub fn negative(&self) -> Option<Self> {
        match self {
            Self::Int(n) => {
                if *n == i64::MIN {
                    None
                } else {
                    Some(Self::Int(-*n))
                }
            }
            Self::Real(x, _) => {
                let bits = x.to_bits();
                proof! {
                    assert((bits ^ 0x8000_0000_0000_0000u64) == if bits >= 0x8000_0000_0000_0000u64 {
                        sub(bits, 0x8000_0000_0000_0000u64)
                    } else {
                        add(bits, 0x8000_0000_0000_0000u64)
                    }) by (bit_vector);
                }
                let y = double(bits ^ MINUS);
                proof! {
                    let flip = bits ^ 0x8000_0000_0000_0000u64;
                    assert((if bits >= 0x8000_0000_0000_0000u64 {
                        sub(bits, 0x8000_0000_0000_0000u64)
                    } else {
                        bits
                    }) == (if flip >= 0x8000_0000_0000_0000u64 {
                        sub(flip, 0x8000_0000_0000_0000u64)
                    } else {
                        flip
                    })) by (bit_vector)
                        requires
                            flip == bits ^ 0x8000_0000_0000_0000u64,
                    ;
                }
                Some(Self::Real(y, java_double(y)))
            }
            _ => None,
        }
    }
}

/// The bit of a double's sign.
#[verus_verify]
pub(crate) const MINUS: u64 = 0x8000_0000_0000_0000;

verus! {

/// The bits of a number are those of a finite double.
pub(crate) proof fn lemma_finite(x: f64)
    requires
        is_finite(x.to_bits_spec()),
    ensures
        x.is_finite_spec(),
{
    let bits = x.to_bits_spec();
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert((bits / 0x10_0000_0000_0000u64) % 2048 != 2047 ==> (if bits >= 0x8000_0000_0000_0000u64 {
        sub(bits, 0x8000_0000_0000_0000u64)
    } else {
        bits
    }) < 0x7ff0_0000_0000_0000u64) by (bit_vector);
}

/// Whether two literals are both numbers, or of one other kind.
pub open spec fn of_a_kind(a: Written, b: Written) -> bool {
    ||| (a is Int || a is Real) && (b is Int || b is Real)
    ||| a is Text && b is Text
    ||| a is Bool && b is Bool
    ||| a is Null && b is Null
}

/// Whether it is the number 0, with either sign.
pub open spec fn is_nought(of: Written) -> bool {
    match of {
        Written::Int(n) => n == 0,
        Written::Real(bits, _) => bits == 0 || bits == 0x8000_0000_0000_0000u64,
        _ => false,
    }
}

/// Whether it is a number above 0.
pub open spec fn is_above_nought(of: Written) -> bool {
    match of {
        Written::Int(n) => n > 0,
        Written::Real(bits, _) => 0 < bits <= 0x7ff0_0000_0000_0000u64,
        _ => false,
    }
}

} // verus!

/// What a literal may stand for.
#[verus_verify]
pub enum Reading {
    /// A value of the field's type.
    Value(Term),
    /// Every address of a network, or the one it is.
    Network(String),
    /// Every time from one to another, that one left out.
    Span(i64, i64),
    /// The time of the run, moved.
    Moment(Term),
    /// A time after every one a module can write, or before.
    Beyond(bool),
    /// A version, whose order no node has.
    Version,
    /// Something Elasticsearch reads and this lowering does not.
    Unread,
}

#[verus_verify]
impl Literal {
    /// It as a value of its own type.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|w: World, at: Scope| #[trigger] worth(w, r, at, itself(self.means())),
    )]
    pub fn term(&self) -> Term {
        let of = match self {
            Self::Null => Constant::Missing,
            Self::Text(text) => Constant::Text(text.clone()),
            Self::Int(n) => Constant::Int(*n),
            Self::Real(x, _) => Constant::Real(*x),
            Self::Bool(is) => Constant::Bool(*is),
        };
        proof_decl! { let ghost v = value_in(of)->0; }
        let r = constant(of);
        proof! {
            let own = itself(self.means());
            assert(v == own);
            assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, own) by {
                assert(worth(w, r, at, v));
            }
        }
        r
    }

    /// It as what a field reads.
    #[verus_spec(r =>
        requires
            !(self is Null),
        ensures
            stands(r, Stands::Value(itself(self.means()))),
    )]
    fn own(&self) -> Reading {
        proof! { reveal(stands); }
        Reading::Value(self.term())
    }

    /// Its type.
    #[verus_spec(r => ensures r == type_of_written(self.means()))]
    pub const fn ty(&self) -> Ty {
        match self {
            Self::Null => Ty::Null,
            Self::Text(_) => Ty::Text,
            Self::Int(_) => Ty::Long,
            Self::Real(..) => Ty::Double,
            Self::Bool(_) => Ty::Bool,
        }
    }

    /// What it stands for beside a field of a type: Elasticsearch gives the text
    /// of a literal to the field, which reads it as one of its own values.
    #[verus_spec(r =>
        ensures
            all_stand(r@, beside(self.means(), ty)),
    )]
    pub fn beside(&self, ty: Ty) -> Vec<Reading> {
        let says = match self {
            Self::Null => return Vec::new(),
            Self::Text(text) => text.clone(),
            Self::Real(_, text) => text.clone(),
            Self::Int(n) => written(*n),
            Self::Bool(true) => "true".to_owned(),
            Self::Bool(false) => "false".to_owned(),
        };
        let is_text = matches!(self, Self::Text(_));
        proof_decl! { let ghost of = self.means(); }
        proof! { assert(says@ == text_of(of)); }
        match ty {
            Ty::Text => vec![read(Constant::Text(says))],
            Ty::Int | Ty::Long | Ty::Double => {
                if is_text {
                    vec![number(&says).unwrap_or(unread())]
                } else {
                    vec![self.own()]
                }
            }
            Ty::Bool => vec![boolean(&says).unwrap_or(unread())],
            Ty::Time => match self {
                Self::Int(ms) => vec![millisecond(*ms).unwrap_or(unread())],
                _ => vec![time(&says)],
            },
            Ty::Ip => {
                if addressed(&says) {
                    vec![network_of(&says)]
                } else {
                    vec![unread()]
                }
            }
            Ty::Unknown => self.beside_any(&says),
            Ty::Version => vec![read(Constant::Text(says)), version()],
            _ => vec![self.own()],
        }
    }

    /// The same beside a field whose type nobody gave.
    #[verus_spec(r =>
        requires
            !(self is Null),
            says@ == text_of(self.means()),
        ensures
            all_stand(r@, beside(self.means(), Ty::Unknown)),
    )]
    fn beside_any(&self, says: &str) -> Vec<Reading> {
        if let Self::Text(_) = self {
            return text_beside_any(says);
        }
        let mut all = vec![read(Constant::Text(says.to_owned())), self.own()];
        proof_decl! { let ghost mut of = seq![Stands::Value(Value::Str(says@)), Stands::Value(itself(self.means()))]; }
        // A number is milliseconds beside a date. One before 1973 is far more
        // often a number.
        let at = match self {
            Self::Int(ms) if *ms >= 100_000_000_000 => millisecond(*ms),
            _ => None,
        };
        if let Some(at) = at {
            all.push(at);
            proof! { of = of.push(indexed::millisecond(self.means()->Int_0)->0); }
        }
        proof! { assert(of =~= beside(self.means(), Ty::Unknown)); }
        all
    }
}

/// What a text stands for beside a field whose type nobody gave.
#[verus_spec(r =>
    ensures
        all_stand(r@, beside(Written::Text(says@), Ty::Unknown)),
)]
fn text_beside_any(says: &str) -> Vec<Reading> {
    let mut all = vec![read(Constant::Text(says.to_owned()))];
    proof_decl! {
        let ghost of = Written::Text(says@);
        let ghost first = seq![Stands::Value(Value::Str(says@))];
        let ghost numbers = some(match number_in(says@) { Some(n) => Some(Stands::Value(n)), None => None });
        let ghost booleans = some(match boolean_in(says@) { Some(is) => Some(Stands::Value(Value::Bool(is))), None => None });
        let ghost dates = when(is_dated(says@), time_in(says@));
        let ghost addresses = network_beside(says@);
        let ghost versions = when(is_version(says@), Stands::Version);
    }
    proof_with! { Ghost(first), Ghost(numbers) }
    push(&mut all, number(says));
    proof_with! { Ghost(first + numbers), Ghost(booleans) }
    push(&mut all, boolean(says));
    let at = if dated(says) { Some(time(says)) } else { None };
    proof_with! { Ghost(first + numbers + booleans), Ghost(dates) }
    push(&mut all, at);
    proof_with! { Ghost(first + numbers + booleans + dates), Ghost(addresses) }
    push(&mut all, network_in(says));
    let version = if in_versions(says) {
        Some(version())
    } else {
        None
    };
    proof_with! { Ghost(first + numbers + booleans + dates + addresses), Ghost(versions) }
    push(&mut all, version);
    proof! {
        assert(first + numbers + booleans + dates + addresses + versions =~= beside(of, Ty::Unknown));
    }
    all
}

/// The addresses of a text beside a field whose type nobody gave.
#[verus_spec(r =>
    ensures
        match r {
            Some(one) => network_beside(says@).len() == 1 && stands(one, network_beside(says@)[0]),
            None => network_beside(says@).len() == 0,
        },
)]
fn network_in(says: &str) -> Option<Reading> {
    if addressed(says) {
        Some(network_of(says))
    } else if is_odd_address(says) {
        Some(unread())
    } else {
        None
    }
}

/// One reading more, where there is one.
#[verus_spec(
    with
        Ghost(before): Ghost<Seq<Stands>>,
        Ghost(more): Ghost<Seq<Stands>>,
    requires
        all_stand(old(all)@, before),
        match one {
            Some(one) => more.len() == 1 && stands(one, more[0]),
            None => more.len() == 0,
        },
    ensures
        all_stand(final(all)@, before + more),
)]
fn push(all: &mut Vec<Reading>, one: Option<Reading>) {
    if let Some(one) = one {
        all.push(one);
    }
}

/// The addresses of a network.
#[verus_spec(r =>
    ensures
        stands(r, Stands::Network(says@)),
)]
fn network_of(says: &str) -> Reading {
    proof! { reveal(stands); }
    Reading::Network(says.to_owned())
}

/// A version.
#[verus_spec(r =>
    ensures
        stands(r, Stands::Version),
)]
const fn version() -> Reading {
    proof! { reveal(stands); }
    Reading::Version
}

/// A reading that nothing here reads.
#[verus_spec(r =>
    ensures
        stands(r, Stands::Unread),
)]
pub(crate) const fn unread() -> Reading {
    proof! { reveal(stands); }
    Reading::Unread
}

/// A constant that is some value.
#[verus_spec(r =>
    requires
        value_in(of) is Some,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, value_in(of)->0),
)]
fn constant(of: Constant) -> Term {
    let r = Term::constant(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, value_in(of)->0) by {
            lemma_constant_worth(w, of, r, at);
        }
    }
    r
}

/// A constant that a field reads.
#[verus_spec(r =>
    requires
        value_in(of) is Some && !(of is Missing),
    ensures
        stands(r, Stands::Value(value_in(of)->0)),
)]
fn read(of: Constant) -> Reading {
    proof! { reveal(stands); }
    Reading::Value(constant(of))
}

/// A whole number as text.
#[verus_spec(r =>
    ensures
        r@ == int_text(n as int),
)]
#[expect(
    clippy::cast_sign_loss,
    reason = "neither is below zero there, which is proved"
)]
pub(crate) fn written(n: i64) -> String {
    let mut out = String::new();
    if n < 0 {
        out.push('-');
        decimal((-(n + 1)) as u64 + 1, &mut out);
    } else {
        decimal(n as u64, &mut out);
    }
    proof! { assert(out@ =~= int_text(n as int)); }
    out
}

/// The digits of a number, behind a text.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + opentide_semantics::text::decimal(n as nat),
    decreases n
)]
pub fn decimal(n: u64, out: &mut String) {
    if n >= 10 {
        decimal(n / 10, out);
    }
    out.push((48 + (n % 10) as u8) as char);
    proof! {
        assert(final(out)@ =~= old(out)@ + opentide_semantics::text::decimal(n as nat));
    }
}

/// A whole number of milliseconds, as the time it is.
#[verus_spec(r =>
    ensures
        match r {
            Some(one) => indexed::millisecond(ms as int) matches Some(of) && stands(one, of),
            None => indexed::millisecond(ms as int) is None,
        },
)]
#[expect(
    clippy::manual_saturating_arithmetic,
    reason = "Verus has no contract for `saturating_add`"
)]
fn millisecond(ms: i64) -> Option<Reading> {
    proof! { reveal(stands); }
    let at = ms.checked_mul(1_000_000)?;
    let end = at.checked_add(1_000_000).unwrap_or(i64::MAX);
    Some(Reading::Span(at, end))
}

/// `true` or `false`.
#[verus_spec(r =>
    ensures
        match r {
            Some(one) => boolean_in(says@) matches Some(of) && stands(one, Stands::Value(Value::Bool(of))),
            None => boolean_in(says@) is None,
        },
)]
fn boolean(says: &str) -> Option<Reading> {
    if says == "true" {
        Some(read(Constant::Bool(true)))
    } else if says == "false" {
        Some(read(Constant::Bool(false)))
    } else {
        None
    }
}

/// The number a text is.
#[verus_spec(r =>
    ensures
        match r {
            Some(one) => number_in(says@) matches Some(of) && stands(one, Stands::Value(of)),
            None => number_in(says@) is None,
        },
)]
fn number(says: &str) -> Option<Reading> {
    let of = match text_number(says)? {
        Number::Whole(n) => Constant::Int(n),
        Number::Real(bits) => Constant::Real(double(bits)),
    };
    Some(read(of))
}

/// A finite number as Java's `Double.toString` writes it, which is the text Elasticsearch
/// compares a text field with: `1.50` is `1.5` and `1e10` is `1.0E10`.
// unproved(library): the digits are those that Rust's formatting finds, which `java_text`
// takes to be `shortest_digits`
#[verus_verify(external_body)]
#[verus_spec(r => ensures x.is_finite_spec() ==> r@ == java_text(x.to_bits_spec()))]
pub fn java_double(x: f64) -> String {
    let size = x.abs();
    let plain = size == 0.0 || (1e-3..1e7).contains(&size);
    // Rust finds how few digits are enough, but there Java has one behind the point always,
    // and takes the even one of two that are as near.
    let short = if plain {
        format!("{x}")
    } else {
        format!("{x:E}")
    };
    let digits = short.split('E').next().and_then(|s| s.split_once('.'));
    let behind = digits.map_or(1, |(_, behind)| behind.len());
    let near = if plain {
        format!("{x:.behind$}")
    } else {
        format!("{x:.behind$E}")
    };
    // Below a power of two the numbers are closer together: there the nearest of so many
    // digits may be another number.
    if near.parse() == Ok(x) { near } else { short }
}

/// The time a text stands for.
#[verus_spec(r =>
    ensures
        stands(r, time_in(says@)),
)]
fn time(says: &str) -> Reading {
    proof! { reveal(stands); }
    match moves(says) {
        Moves::By(by) => Reading::Moment(moment(&by)),
        Moves::Unread => Reading::Unread,
        Moves::None => match date(says) {
            Some(Date::Span(from, to)) => Reading::Span(from, to),
            Some(Date::Beyond(after)) => Reading::Beyond(after),
            None => Reading::Unread,
        },
    }
}

/// The time of the run, moved: whether each is added, and its length.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, moved(Value::Time(w.run.now), steps(by@))),
)]
fn moment(by: &[(bool, i64)]) -> Term {
    let mut at = Term::now();
    let mut i = 0;
    proof! {
        assert(steps(by@).take(0) =~= Seq::empty());
        assert forall|w: World, here: Scope| #[trigger] worth(w, at, here, Value::Time(w.run.now)) by {
            lemma_now_worth(w, at, here);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by.len(),
            plainly(at.formal()),
            forall|w: World, here: Scope| #[trigger] worth(w, at, here, moved(Value::Time(w.run.now), steps(by@).take(i as int))),
        decreases by.len() - i
    ))]
    while i < by.len() {
        let (adds, length) = by[i];
        let name = if adds { "add" } else { "subtract" };
        let step = constant(Constant::Duration(Duration(length)));
        proof_decl! { let ghost (before, moves) = (at, steps(by@)); }
        proof_decl! { let ghost own = step; }
        at = Term::call(name, vec![at, step]);
        proof! {
            assert(moves.take(i + 1).drop_last() =~= moves.take(i as int));
            assert(moves.take(i + 1).last() == (adds, length as int));
            assert forall|w: World, here: Scope| #[trigger] worth(w, at, here, moved(Value::Time(w.run.now), moves.take(i + 1))) by {
                let v = moved(Value::Time(w.run.now), moves.take(i as int));
                assert(worth(w, before, here, v));
                assert(worth(w, own, here, Value::Duration(length as int)));
                lemma_moved_plain(Value::Time(w.run.now), moves.take(i as int));
                lemma_moved_worth(w, at, adds, before, own, here, v, Value::Duration(length as int));
            }
        }
        i += 1;
    }
    proof! { assert(steps(by@).take(by@.len() as int) =~= steps(by@)); }
    at
}

verus! {

/// A time that is moved is a time, or none.
proof fn lemma_moved_plain(now: Value, by: Seq<(bool, int)>)
    requires
        now is Time,
    ensures
        moved(now, by) is Time || moved(now, by) is Missing,
    decreases by.len(),
{
    if by.len() > 0 {
        lemma_moved_plain(now, by.drop_last());
    }
}

/// The time of the run.
proof fn lemma_now_worth(w: World, now: Term, at: Scope)
    requires
        forall|x: means::Term| #[trigger] says_term(now.formal(), x) ==> x == means::Term::Now,
    ensures
        worth(w, now, at, Value::Time(w.run.now)),
{
    assert forall|x: means::Term| #[trigger] says_term(now.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Time(w.run.now),
    ) by {
        reveal(gives);
        reveal(term);
    }
}

/// A call that moves a time.
proof fn lemma_moved_worth(
    w: World,
    r: Term,
    adds: bool,
    of: Term,
    by: Term,
    at: Scope,
    v: Value,
    length: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of, by]),
                xs,
            ) && says_function(
                call_json(
                    if adds {
                        "add"@
                    } else {
                        "subtract"@
                    },
                    each(seq![of, by]),
                ),
                f,
            )),
        worth(w, of, at, v),
        worth(w, by, at, length),
        !(v is List) && length is Duration,
    ensures
        worth(w, r, at, moves_to(adds, v, length)),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        moves_to(adds, v, length),
    ) by {
        let (f, xs) = (x->Call_0, x->Call_1);
        let name = if adds {
            "add"@
        } else {
            "subtract"@
        };
        reveal_strlit("add");
        reveal_strlit("subtract");
        reveal_strlit("type_of");
        lemma_known(name, each(seq![of, by]), f);
        let all = each(seq![of, by])->List_0;
        assert(all.len() == 2 && all[0] == of.formal() && all[1] == by.formal());
        assert(says_term(of.formal(), xs[0]) && says_term(by.formal(), xs[1]));
        lemma_moved_gives(w, adds, xs, at, v, length);
    }
}

} // verus!

/// A pattern of `:` or `like`, where every `\` is one of the text.
#[verus_verify]
#[verus_spec(r => ensures r@ == doubled(pattern@))]
pub fn glob(pattern: &str) -> String {
    let all = characters(pattern);
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(all@.skip(0) =~= pattern@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == pattern@,
            out@ + doubled(all@.skip(i as int)) =~= doubled(pattern@),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost (before, rest) = (out@, all@.skip(i as int)); }
        let c = all[i];
        if c == '\\' {
            out.push('\\');
        }
        out.push(c);
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= all@.skip(i + 1));
            assert(out@ + doubled(rest.skip(1)) =~= before + doubled(rest));
        }
        i += 1;
    }
    proof! { assert(out@ + doubled(all@.skip(all@.len() as int)) =~= out@); }
    out
}

verus! {

/// A text with a `\` before each `\`.
pub open spec fn doubled(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text[0] == '\\' {
        seq!['\\', '\\'] + doubled(text.skip(1))
    } else {
        seq![text[0]] + doubled(text.skip(1))
    }
}

/// Whether `made` is the regular expression that `expression` writes for the
/// pattern. It is not defined: what `expression` writes is held by the unit test
/// `a_pattern_is_written_as_the_regular_expression_of_a_script`, character by
/// character, and by the measured cases that read it.
pub uninterp spec fn expression_of(pattern: Seq<char>, made: Seq<char>) -> bool;

/// Whether the regular expression `made`, as a script's module reads it, has the
/// whole of the texts that a pattern of `:` and `like` has there. What the
/// uninterpreted `expression_of` is to be: it is not proved of it.
pub open spec fn expresses(made: Seq<char>, pattern: Seq<char>) -> bool {
    forall|case: Case, s: Seq<char>|
        case is Exact || case is Ascii ==> (#[trigger] regex_matches(
            Dialect::Re2,
            made,
            Seq::empty(),
            case,
            Asks::Whole,
            s,
        ) matches Some(found) && (found.len() > 0) == globbed_in_lines(
            fold(case, s),
            like_shape(fold(case, pattern)),
        ))
}

} // verus!

/// Whether a pattern has a wildcard.
#[verus_verify]
#[verus_spec(r => ensures r == has_wildcard(pattern@))]
pub fn wild(pattern: &str) -> bool {
    let all = characters(pattern);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == pattern@,
            forall|j: int| 0 <= j < i ==> #[trigger] all@[j] != '*' && all@[j] != '?',
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == '*' || all[i] == '?' {
            proof! { assert(pattern@.contains(all@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// A pattern as the regular expression a script makes of it. Its wildcards take
/// no end of a line.
// unproved(vendor): that RE2 reads what is written here as the pattern (`expresses`). It
// takes RE2's parser and matcher over every pattern; a unit test holds what is written
#[verus_verify(external_body)]
#[verus_spec(r => ensures expression_of(pattern@, r@))]
pub fn expression(pattern: &str) -> String {
    const ANY: &str = "[^\\n\\r\u{85}\u{2028}\u{2029}]";
    let mut out = String::new();
    for c in pattern.chars() {
        match c {
            '*' => out.push_str(&format!("{ANY}*")),
            '?' => out.push_str(ANY),
            c => quoted(&mut out, c),
        }
    }
    out
}

/// A text as a regular expression of itself.
// unproved(library): that the engine finds in it the text and nothing else is
// taken as given where it is used (`captured` of the texts of a script).
pub fn literally(text: &str) -> String {
    let mut out = String::new();
    text.chars().for_each(|c| quoted(&mut out, c));
    out
}

verus! {

/// Whether each expression of a module has, in a letter case, the texts that one of
/// `regex~` has on a field.
pub open spec fn finds_alike(patterns: Seq<String>, made: Seq<String>, case: Case) -> bool {
    &&& made.len() == patterns.len()
    &&& forall|i: int, s: Seq<char>|
        0 <= i < made.len() ==> #[trigger] in_lucene(patterns[i]@, true, s) == match regex_matches(
            Dialect::Lucene,
            made[i]@,
            "s"@,
            case,
            Asks::Whole,
            s,
        ) {
            Some(found) => Some(found.len() > 0),
            None => None,
        }
}

/// Whether this is how a module says the expressions of `regex~` on a field, so
/// that it finds what Elasticsearch does.
pub open spec fn folds_as(patterns: Seq<String>, made: Option<Folded>) -> bool {
    match made {
        None => true,
        Some(Folded::Every(texts)) => finds_alike(patterns, texts@, Case::Simple),
        Some(Folded::Written(texts)) => finds_alike(patterns, texts@, Case::Exact),
    }
}

} // verus!

/// How a module says the expressions of `regex~` on a field.
#[verus_verify]
pub enum Folded {
    /// As written, with every letter in either case.
    Every(Vec<String>),
    /// With each case of each letter outside a range written out.
    Written(Vec<String>),
}

/// The expressions of `regex~` on a field as Elasticsearch reads them, where they
/// take more than one text: every letter in either case, but for those of a
/// range, which stays as written. `None` where no node says it.
// unproved(vendor): that a pattern with its cases written out has the texts that Lucene's
// reading of any letter case has. A unit test holds what it writes, and the measured cases
// what it finds
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        folds_as(patterns@, r),
        r is None == not_folded(patterns@.map_values(|p: String| p@)),
)]
pub fn folded(patterns: &[String]) -> Option<Folded> {
    let each: Vec<Spelled> = patterns.iter().map(|p| spelled(p)).collect();
    if each.iter().any(|one| one.unsaid) {
        return None;
    }
    if !each.iter().any(|one| one.ranged) {
        return Some(Folded::Every(patterns.to_vec()));
    }
    if each.iter().any(|one| one.unwritten) {
        return None;
    }
    let texts = each.into_iter().map(|one| one.text).collect();
    Some(Folded::Written(texts))
}

/// A pattern with each case of its letters, and what stands in the way.
struct Spelled {
    text: String,
    /// A range holds a letter.
    ranged: bool,
    /// It has a letter outside a range whose cases are not written out: one
    /// that is not ASCII, or an escape.
    unwritten: bool,
    /// It has a dotted or dotless `i`, which Lucene folds in one direction only, or a
    /// range of one letter beside another member of its class.
    unsaid: bool,
}

impl Spelled {
    /// A letter in every case, and any other character as it stands. `class`: it is
    /// one of a class.
    fn letter(&mut self, c: char, class: bool) {
        if !c.is_ascii_alphabetic() {
            self.unwritten |= cased(c);
            self.text.push(c);
        } else if class {
            every_case(&mut self.text, c);
        } else {
            self.text.push('[');
            every_case(&mut self.text, c);
            self.text.push(']');
        }
    }

    /// What a `\` stands before.
    fn escape(&mut self, of: Option<char>) {
        self.text.push('\\');
        if let Some(c) = of {
            self.unwritten |= cased(c) && !matches!(c, 'd' | 'D' | 's' | 'S' | 'w' | 'W');
            self.text.push(c);
        }
    }

    /// A quoted text is one thing to the operator behind it: a group.
    fn quote(&mut self, chars: &mut Peekable<Chars<'_>>) {
        self.text.push('(');
        for c in chars.by_ref().take_while(|c| *c != '"') {
            match c {
                // The index reads a bare `<1-9>` as the numbers between.
                '<' | '>' => self.text.extend(['\\', c]),
                c if c.is_ascii_punctuation() => quoted(&mut self.text, c),
                c => self.letter(c, false),
            }
        }
        self.text.push(')');
    }

    /// A class, behind its `[`: one member at least, so that a `]` may be the first.
    /// An escaped character starts no range, and one may end it. A range of one letter
    /// folds where it is the whole class and not beside another member, which the
    /// module's reader does not tell apart.
    fn class(&mut self, chars: &mut Peekable<Chars<'_>>) {
        self.text.push('[');
        self.text.extend(chars.next_if_eq(&'^'));
        let (mut members, mut one_letter) = (0_usize, false);
        while let Some(low) = chars.next() {
            members += 1;
            if low == '\\' {
                self.escape(chars.next());
            } else if chars.next_if_eq(&'-').is_some() {
                let escaped = chars.next_if_eq(&'\\').is_some();
                let Some(high) = chars.next() else { return };
                if low == high && cased(low) {
                    one_letter = true;
                    self.letter(low, true);
                } else {
                    self.ranged |= low != high && holds_letters(low, high);
                    self.text.extend([low, '-']);
                    self.text.extend(escaped.then_some('\\'));
                    self.text.push(high);
                }
            } else {
                self.letter(low, true);
            }
            if chars.next_if_eq(&']').is_some() {
                self.text.push(']');
                break;
            }
        }
        self.unsaid |= one_letter && members > 1;
    }
}

// unproved(vendor): it is what `folded` says of one pattern, in Lucene's syntax
fn spelled(pattern: &str) -> Spelled {
    let mut out = Spelled {
        text: String::new(),
        ranged: false,
        unwritten: false,
        unsaid: pattern.contains(['\u{130}', '\u{131}']),
    };
    let mut chars = pattern.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' => out.quote(&mut chars),
            '\\' => out.escape(chars.next()),
            '[' => out.class(&mut chars),
            c => out.letter(c, false),
        }
    }
    out
}

/// The characters that are a letter of ASCII in another case: beside its
/// capital and its small one, the long `s` and the Kelvin sign.
#[verus_verify]
#[verus_spec(
    requires
        is_letter(c),
    ensures
        final(out)@ == old(out)@ + cases_of(c),
)]
fn every_case(out: &mut String, c: char) {
    let (small, capital) = if c >= 'a' {
        (c, ((c as u8) - 32) as char)
    } else {
        (((c as u8) + 32) as char, c)
    };
    out.push(small);
    out.push(capital);
    if small == 's' {
        out.push('\u{17f}');
    } else if small == 'k' {
        out.push('\u{212a}');
    }
    proof! { assert(out@ =~= old(out)@ + cases_of(c)); }
}

/// Whether a character has another case.
// unproved(library): Rust's tables of letter case
#[verus_verify(external_body)]
fn cased(c: char) -> bool {
    !c.to_lowercase().eq([c]) || !c.to_uppercase().eq([c])
}

/// Whether a range of a class may hold a letter. One that leaves ASCII may.
#[verus_verify]
#[verus_spec(r =>
    ensures
        !r ==> forall|c: char|
            low <= c <= high ==> #[trigger] (c as u32) < 128 && !is_letter(c),
)]
const fn holds_letters(low: char, high: char) -> bool {
    low > '\x7f' || high > '\x7f' || (low <= 'Z' && high >= 'A') || (low <= 'z' && high >= 'a')
}

verus! {

/// Whether a character is a letter of ASCII.
spec fn is_letter(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')
}

/// A letter of ASCII in every case: its small one, its capital, and the other
/// character that Unicode folds to it.
spec fn cases_of(c: char) -> Seq<char> {
    let small = if c >= 'a' {
        c
    } else {
        ((c as u32 + 32) as u8) as char
    };
    let capital = ((small as u32 - 32) as u8) as char;
    seq![small, capital] + if small == 's' {
        seq!['\u{17f}']
    } else if small == 'k' {
        seq!['\u{212a}']
    } else {
        Seq::empty()
    }
}

} // verus!

/// A character of a text, as a script's regular expression says it. There `<` and
/// `>` mean nothing by themselves, and a module reads no `\<`, the edge of a word
/// to some dialects.
fn quoted(out: &mut String, c: char) {
    if c.is_ascii_punctuation() && c != '<' && c != '>' {
        out.push('\\');
    }
    out.push(c);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn length(says: &str) -> Option<i64> {
        match time(says) {
            Reading::Span(from, to) => Some((to - from) / 1_000_000),
            _ => None,
        }
    }

    #[test]
    fn a_date_is_all_of_a_day_and_a_time_all_of_what_it_leaves_out() {
        assert_eq!(length("2024"), Some(86_400_000));
        assert_eq!(length("2024-02"), Some(86_400_000));
        assert_eq!(length("2024-03-06"), Some(86_400_000));
        assert_eq!(length("2024-03-06T10"), Some(3_600_000));
        assert_eq!(length("2024-03-06T10:17"), Some(60_000));
        assert_eq!(length("2024-03-06T10:17:36Z"), Some(1_000));
        assert_eq!(length("2024-03-06T10:17:36.123+01:00"), Some(1));
        assert_eq!(length("2024-03-06T10:17:36.1"), Some(1));
        assert_eq!(length("2024-03-06T10:17:36.1239"), Some(1));
        assert_eq!(length("yesterday"), None);
    }

    #[test]
    fn a_pattern_is_quoted_but_for_its_wildcards() {
        assert_eq!(glob(r"a\*"), r"a\\*");
        assert_eq!(literally("a.b*"), r"a\.b\*");
        assert_eq!(literally("<a>/b"), r"<a>\/b");
        assert_eq!(spelled(r#""<1"-"9>"[a-c]"#).text, r"(\<1)-(9\>)[a-c]");
        // Outside quotes they stay: the index reads the numbers between.
        assert_eq!(spelled("<1-9>").text, "<1-9>");
    }

    /// The regular expression that a script makes of a pattern, written out for
    /// every character: a wildcard takes no end of a line, and a character that
    /// is punctuation is quoted but for `<` and `>`.
    #[test]
    fn a_pattern_is_written_as_the_regular_expression_of_a_script() {
        const ANY: &str = "[^\\n\\r\u{85}\u{2028}\u{2029}]";
        assert_eq!(expression(""), "");
        assert_eq!(expression("*"), format!("{ANY}*"));
        assert_eq!(expression("?"), ANY);
        assert_eq!(expression("a?."), format!("a{ANY}\\."));
        assert_eq!(expression("a*b?c"), format!("a{ANY}*b{ANY}c"));
        for c in (0..=0x7f_u8).map(char::from) {
            let said = expression(&c.to_string());
            let quoted = c.is_ascii_punctuation() && c != '<' && c != '>';
            match c {
                '*' => assert_eq!(said, format!("{ANY}*")),
                '?' => assert_eq!(said, ANY),
                c if quoted => assert_eq!(said, format!("\\{c}"), "{c:?}"),
                c => assert_eq!(said, c.to_string(), "{c:?}"),
            }
        }
        // Not ASCII is left as it is, also a character that ends a line.
        for c in ['\u{85}', '\u{2028}', '\u{2029}', 'é', '😀'] {
            assert_eq!(expression(&c.to_string()), c.to_string());
        }
    }

    #[test]
    fn a_number_is_digits() {
        for read in ["4624", "-1.5", "+7", "1e3", "2.5E-1", "1.", ".5"] {
            assert!(number(read).is_some(), "{read}");
        }
        for not in ["", ".", "nan", "0x1", "1e", "1.2.3", "--1", "inf", "1e400"] {
            assert!(number(not).is_none(), "{not}");
        }
    }

    #[test]
    fn a_double_is_written_as_java_writes_it() {
        for (x, java) in [
            (1.5, "1.5"),
            (-1.5, "-1.5"),
            (2.0, "2.0"),
            (0.0, "0.0"),
            (-0.0, "-0.0"),
            (0.001, "0.001"),
            (0.000_999, "9.99E-4"),
            (0.000_01, "1.0E-5"),
            (9_999_999.0, "9999999.0"),
            (9_999_999.5, "9999999.5"),
            (1e7, "1.0E7"),
            (12_345_678.9, "1.23456789E7"),
            (-1e10, "-1.0E10"),
            (1.0 / 49.0, "0.02040816326530612"),
            (2e23, "2.0E23"),
            (f64::MAX, "1.7976931348623157E308"),
            (f64::MIN_POSITIVE, "2.2250738585072014E-308"),
            (5e-324, "4.9E-324"),
            (2.0_f64.powi(-24), "5.960464477539063E-8"),
            (2.0_f64.powi(89), "6.189700196426902E26"),
            (1_048_576.000_488_281_3, "1048576.0004882812"),
            (2_213_626_658_825_571.2, "2.2136266588255712E15"),
        ] {
            assert_eq!(java_double(x), java);
        }
    }

    #[test]
    fn a_text_that_looks_like_a_date_is_never_dropped() {
        for like in [
            "now",
            "now/d",
            "now-1M",
            "now+1d",
            "2024-03",
            "2024-03-06||+1d",
            "2024||/y",
        ] {
            assert!(dated(like), "{like}");
        }
        for not in ["nowhere", "2024", "2024-abc", "10-20", "2024-031", "4624"] {
            assert!(!dated(not), "{not}");
        }
        assert!(matches!(time("9999-12-31"), Reading::Beyond(true)));
        assert!(matches!(
            time("1500-01-01T10:00:00Z"),
            Reading::Beyond(false)
        ));
        assert!(matches!(time("9999-13-31"), Reading::Unread));
    }

    #[test]
    fn letters_fold_and_ranges_do_not() {
        let letters_folded = |pattern: &str| match folded(&[pattern.to_owned()]) {
            Some(Folded::Written(texts)) => texts.into_iter().next(),
            _ => None,
        };
        assert_eq!(letters_folded("[a-z]b1").as_deref(), Some("[a-z][bB]1"));
        assert_eq!(
            letters_folded(r"[^x-zq]\w\.").as_deref(),
            Some(r"[^x-zqQ]\w\.")
        );
        assert_eq!(
            letters_folded(r#""a.b"[c-d]"#).as_deref(),
            Some(r"([aA]\.[bB])[c-d]")
        );
        for (pattern, says) in [
            // A quoted text is one thing to an operator.
            (r#""ab"+x?|[y-z]"#, "([aA][bB])+[xX]?|[y-z]"),
            (r#"""|[y-z]"#, "()|[y-z]"),
            // What ends a range, and a `]` that ends no class.
            (r"[A-\[]x", r"[A-\[][xX]"),
            (r"[A-\[]b".trim_start_matches('?'), r"[A-\[][bB]"),
            ("[A-]]x", "[A-]][xX]"),
            (r"[^A-\]]x", r"[^A-\]][xX]"),
            ("[]-a]x", "[]-a][xX]"),
            // A range of one letter is that letter.
            ("[a-a]x|[y-z]", "[aA][xX]|[y-z]"),
        ] {
            assert_eq!(letters_folded(pattern).as_deref(), Some(says), "{pattern}");
        }
        // Every letter of these folds as the node says.
        for same in [
            "abc",
            "[abc]",
            "[0-9]x",
            r"[\w-]a",
            "[a-a]x",
            "[a-ab]x|[y-z]",
        ] {
            assert_eq!(letters_folded(same), None, "{same}");
        }
    }

    #[test]
    fn a_text_is_an_address_or_a_version_by_its_form() {
        for of in ["10.0.0.1", "10.0.0.0/8", "::1", "fe80::/10"] {
            assert!(addressed(of), "{of}");
        }
        for not in ["10.0.0", "10.0.0.0/129", "a", ""] {
            assert!(!addressed(not), "{not}");
        }
        for of in ["1.2", "1.2.3"] {
            assert!(in_versions(of), "{of}");
        }
        for not in ["1", "1.", "1.a", ""] {
            assert!(!in_versions(not), "{not}");
        }
    }
}
