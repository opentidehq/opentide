//! One value compared with another (specs/mir.md, "Predicates").

use std::cmp::Ordering;

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{self as formal, converted, folded as formal_folded, in_network};
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, regex_matches};
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means, key, keys, rank, two_to};
use opentide_semantics::words::{As, Case, Dialect, Span, Wildcards, WordPart};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};

#[cfg(verus_keep_ghost)]
use crate::address::network_of;
use crate::address::{Network, network};
use crate::as_text::as_text;
use crate::budget::{Budget, DEFAULT_BUDGET};
#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::found::contains;
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::is_unanswered;
use crate::keyed::{again, one};
#[cfg(verus_keep_ghost)]
use crate::matches::all_of;
use crate::matches::first;
use crate::matching::{ends, matches, pieces, starts_at};
use crate::moment::time;
use crate::numeral::{as_number, number};
use crate::pattern::needed;
use crate::read::{characters, part};
use crate::stand::{same_key, stand, type_rank};
use crate::unicode::folded;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::worded::is_cut;
use crate::worded::{Cut, has_as_word};

/// How two values compare, its options taken.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Operator<'a> {
    /// Equal.
    Eq,
    /// Less.
    Lt,
    /// Less or equal.
    Le,
    /// Greater.
    Gt,
    /// Greater or equal.
    Ge,
    /// Starts with.
    Prefix,
    /// Ends with.
    Suffix,
    /// Contains.
    Contains,
    /// Matches a pattern with these wildcards.
    Glob(Wildcards),
    /// Matches a regular expression of this dialect, with these flags.
    Regex(Dialect, &'a str, Span),
    /// Has the value, or its words, as words.
    Word(Cut<'a>, WordPart),
    /// Is in the network.
    Cidr,
}

/// A comparison, its options taken.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Comparison<'a> {
    /// How.
    pub op: Operator<'a>,
    /// Letter case.
    pub case: Case,
    /// What both sides are converted to first.
    pub convert: Option<As>,
}

verus! {

/// Whether it searches for a regular expression: one that is written, or that
/// of a word, in a tokenizer the module defines.
pub open spec fn searches(op: Operator<'_>) -> bool {
    op is Regex || (op matches Operator::Word(cut, _) && cut is Own)
}

/// Whether it is the operator of a test in an environment.
pub open spec fn is_op(of: Operator<'_>, e: Env, own: Map<Text, Text>, op: means::Op) -> bool {
    match (of, op) {
        (Operator::Eq, means::Op::Eq) => true,
        (Operator::Lt, means::Op::Lt) => true,
        (Operator::Le, means::Op::Le) => true,
        (Operator::Gt, means::Op::Gt) => true,
        (Operator::Ge, means::Op::Ge) => true,
        (Operator::Prefix, means::Op::Prefix) => true,
        (Operator::Suffix, means::Op::Suffix) => true,
        (Operator::Contains, means::Op::Contains) => true,
        (Operator::Glob(w), means::Op::Glob(open)) => w == taken(e, open),
        (Operator::Word(cut, part), means::Op::Word(tokenizer, asked)) => part == taken(e, asked)
            && is_cut(cut, own, taken(e, tokenizer)),
        (Operator::Regex(dialect, flags, span), means::Op::Regex(asked, with, over)) => dialect
            == taken(e, asked) && flags@ == with && span == taken(e, over),
        (Operator::Cidr, means::Op::Cidr) => true,
        _ => false,
    }
}

/// Whether it is the comparison of a test in an environment.
pub open spec fn is_of(of: Comparison<'_>, e: Env, own: Map<Text, Text>, p: means::Test) -> bool {
    &&& is_op(of.op, e, own, p.op)
    &&& of.case == taken(e, p.case)
    &&& of.convert == taken_if(e, p.convert)
}

/// Whether these are the folded characters of a tested text, for an operator that
/// looks in them.
pub open(crate) spec fn is_ready(by: Comparison<'_>, tested: Means, f: Seq<char>) -> bool {
    &&& by.op is Prefix || by.op is Suffix || by.op is Contains || by.op is Glob || by.op is Word
    &&& by.convert is None || by.convert == Some(As::Auto) || by.convert == Some(As::Str)
    &&& opentide_semantics::value::one(tested) matches Means::Str(s) && f == fold(by.case, s)
}

/// Two values, as the definition has them.
pub open spec fn both_of(of: Option<(Value, Value)>) -> Option<(Means, Means)> {
    match of {
        Some((a, b)) => Some((value_of(a), value_of(b))),
        None => None,
    }
}

} // verus!

/// A truth value of a condition.
#[verus_spec(r =>
    ensures
        r == formal::said(b),
)]
pub(crate) fn said(b: bool) -> Truth {
    if b { Truth::True } else { Truth::False }
}

/// Whether two texts are the same.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
pub(crate) fn same_text(a: &[char], b: &str) -> bool {
    // It isn't copied, so this costs no more than the part they share.
    let mut rest = b.chars();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rest.obeys_prophetic_iter_laws(),
            i <= a@.len(),
            i <= b@.len(),
            rest.remaining() == b@.skip(i as int),
            a@.take(i as int) == b@.take(i as int),
        decreases a@.len() - i,
    ))]
    loop {
        proof! {
            assert(a@.len() == i ==> a@.take(i as int) =~= a@);
            assert(b@.len() == i ==> b@.take(i as int) =~= b@);
        }
        match rest.next() {
            None => return i == a.len(),
            Some(c) => {
                proof! { assert(c == b@[i as int]); }
                if i == a.len() {
                    return false;
                }
                if a[i] != c {
                    proof! { assert(a@[i as int] != b@[i as int]); }
                    return false;
                }
                proof! {
                    assert(a@.take(i + 1) =~= a@.take(i as int).push(c));
                    assert(b@.take(i + 1) =~= b@.take(i as int).push(c));
                    assert(b@.skip(i as int).skip(1) =~= b@.skip(i + 1));
                    assert(b@.skip(i as int).drop_first() =~= b@.skip(i + 1));
                }
                i += 1;
            }
        }
    }
}

/// A value as a boolean; `missing` when it does not convert.
#[verus_spec(r =>
    ensures
        value_of(r) == cast(value_of(*of), Kind::Bool, None, Fraction::Cut),
)]
pub(crate) fn to_bool(of: &Value) -> Value {
    proof! { lemma_one_twice(value_of(*of)); }
    let of = one(of);
    if let Value::Bool(b) = of {
        return Value::Bool(*b);
    }
    let Some(text) = as_text(of) else {
        return Value::Missing;
    };
    let text = characters(text.as_str());
    let text = folded(Case::Ascii, text.as_slice());
    if same_text(text.as_slice(), "true") {
        Value::Bool(true)
    } else if same_text(text.as_slice(), "false") {
        Value::Bool(false)
    } else {
        Value::Missing
    }
}

/// A value as a time, a number being none; `missing` when it does not convert.
#[verus_spec(r =>
    ensures
        value_of(r) == cast(value_of(*of), Kind::Time, None, Fraction::Cut),
)]
fn to_time(of: &Value) -> Value {
    proof! { lemma_one_twice(value_of(*of)); }
    match one(of) {
        Value::Time(n) => Value::Time(*n),
        Value::Str(s) => match time(s) {
            Some(n) => Value::Time(n),
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// A value as an address; `missing` when it does not convert.
#[verus_spec(r =>
    ensures
        value_of(r) == cast(value_of(*of), Kind::Ip, None, Fraction::Cut),
)]
pub(crate) fn to_ip(of: &Value) -> Value {
    match one(of) {
        Value::Ip(six, n) => Value::Ip(*six, *n),
        Value::Str(s) => match network(s) {
            Some(n) => match n.prefix {
                None => Value::Ip(n.six, n.number),
                Some(_) => Value::Missing,
            },
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// Two values, unless one is missing.
#[verus_spec(r =>
    ensures
        both_of(r) == if a is Missing || b is Missing {
            None
        } else {
            Some((value_of(a), value_of(b)))
        },
)]
fn unless_missing(a: Value, b: Value) -> Option<(Value, Value)> {
    if matches!(a, Value::Missing) || matches!(b, Value::Missing) {
        None
    } else {
        Some((a, b))
    }
}

/// Both as text.
#[verus_spec(r =>
    ensures
        both_of(r) == converted(Some(As::Str), value_of(*a), value_of(*b)),
)]
fn texts(a: &Value, b: &Value) -> Option<(Value, Value)> {
    match (as_text(a), as_text(b)) {
        (Some(a), Some(b)) => Some((Value::Str(a), Value::Str(b))),
        _ => None,
    }
}

/// Both sides, "converted first, as `cast` does"; `None` when one does not.
#[verus_spec(r =>
    ensures
        both_of(r) == converted(to, value_of(*a), value_of(*b)),
)]
pub(crate) fn both(to: Option<As>, a: &Value, b: &Value) -> Option<(Value, Value)> {
    match to {
        None => Some((again(a), again(b))),
        Some(As::Auto) => match (number(a), number(b)) {
            (Some(a), Some(b)) => Some((a, b)),
            _ => texts(a, b),
        },
        Some(As::Number) => match (as_number(a), as_number(b)) {
            (Some(a), Some(b)) => Some((a, b)),
            _ => None,
        },
        Some(As::Str) => texts(a, b),
        Some(As::Bool) => unless_missing(to_bool(a), to_bool(b)),
        Some(As::Time) => unless_missing(to_time(a), to_time(b)),
        Some(As::Ip) => unless_missing(to_ip(a), to_ip(b)),
    }
}

/// A number without its last so many binary digits.
#[verus_spec(r =>
    ensures
        r as nat == n as nat / two_to(digits as nat),
    decreases digits,
)]
fn top(n: u128, digits: u32) -> u128 {
    if digits == 0 {
        proof! {
            assert(two_to(0) == 1);
            vstd::arithmetic::div_mod::lemma_div_basics(n as int);
        }
        return n;
    }
    proof! {
        let rest = two_to((digits - 1) as nat);
        crate::rules::lemma_two_to((digits - 1) as nat, 0);
        vstd::arithmetic::div_mod::lemma_div_denominator(n as int, 2, rest as int);
    }
    top(n / 2, digits - 1)
}

/// The address or network a value is.
#[verus_spec(r =>
    ensures
        match opentide_semantics::value::one(value_of(*of)) {
            Means::Ip(six, n) => r matches Some(r) && network_of(r) == (six, n, None::<nat>),
            Means::Str(s) => match r {
                Some(r) => read_network(s) == Some(network_of(r)),
                None => read_network(s) is None,
            },
            _ => r is None,
        },
)]
fn place_of(of: &Value) -> Option<Network> {
    match one(of) {
        Value::Ip(six, n) => Some(Network {
            six: *six,
            number: *n,
            prefix: None,
        }),
        Value::Str(s) => network(s),
        _ => None,
    }
}

/// Whether an address is in a network.
#[verus_spec(r =>
    ensures
        r == in_network(value_of(*address), value_of(*of)),
)]
pub(crate) fn within(address: &Value, of: &Value) -> Truth {
    let (Some(address), Some(of)) = (place_of(address), place_of(of)) else {
        return Truth::Unknown;
    };
    if address.prefix.is_some() {
        return Truth::Unknown;
    }
    let whole: u32 = if of.six { 128 } else { 32 };
    let prefix = match of.prefix {
        Some(prefix) => u32::from(prefix),
        None => whole,
    };
    if prefix > whole {
        return Truth::Unknown;
    }
    said(
        address.six == of.six
            && top(address.number, whole - prefix) == top(of.number, whole - prefix),
    )
}

/// A value with a text's letter case folded.
#[verus_spec(r =>
    ensures
        value_of(r) == formal_folded(case, value_of(*of)),
)]
fn fold_value(case: Case, of: &Value) -> Value {
    match one(of) {
        Value::Str(s) => {
            let s = characters(s);
            let s = folded(case, s.as_slice());
            let text = part(s.as_slice(), 0, s.len());
            proof! { assert(s@.subrange(0, s@.len() as int) =~= s@); }
            Value::Str(text)
        }
        of => again(of),
    }
}

verus! {

/// "A list of one value is that value", and what it is is no list of one.
pub(crate) proof fn lemma_one_twice(v: Means)
    ensures
        opentide_semantics::value::one(opentide_semantics::value::one(v))
            == opentide_semantics::value::one(v),
        !(opentide_semantics::value::one(v) matches Means::List(all) && all.len() == 1),
        key(opentide_semantics::value::one(v)) == key(v),
    decreases v,
{
    if let Means::List(all) = v {
        if all.len() == 1 {
            lemma_one_twice(all[0]);
        }
    }
}

} // verus!

/// How two values are ordered; `None` "between types that have none".
#[verus_spec(r =>
    ensures
        match r {
            Some(o) => rank(key(value_of(*a))) == rank(key(value_of(*b)))
                && o == ordering(keys(key(value_of(*a)), key(value_of(*b)))),
            None => rank(key(value_of(*a))) != rank(key(value_of(*b))),
        },
)]
pub(crate) fn ordered(a: &Value, b: &Value) -> Option<Ordering> {
    proof! {
        lemma_one_twice(value_of(*a));
        lemma_one_twice(value_of(*b));
    }
    if type_rank(one(a)) == type_rank(one(b)) {
        Some(stand(a, b))
    } else {
        None
    }
}

/// Whether two values stand as an operator asks; `Unknown` where they have no
/// order.
#[verus_spec(r =>
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
    ensures
        r == {
            let (x, y) = (key(value_of(*a)), key(value_of(*b)));
            if rank(x) != rank(y) {
                Truth::Unknown
            } else {
                formal::said(match op {
                    Operator::Lt => keys(x, y) is Before,
                    Operator::Le => !(keys(x, y) is After),
                    Operator::Gt => keys(x, y) is After,
                    _ => !(keys(x, y) is Before),
                })
            }
        },
)]
fn in_order(op: Operator<'_>, a: &Value, b: &Value) -> Truth {
    let Some(stands) = ordered(a, b) else {
        return Truth::Unknown;
    };
    said(match op {
        Operator::Lt => matches!(stands, Ordering::Less),
        Operator::Le => !matches!(stands, Ordering::Greater),
        Operator::Gt => matches!(stands, Ordering::Greater),
        _ => !matches!(stands, Ordering::Less),
    })
}

/// Whether a text matches a regular expression.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => match regex_matches(
                dialect,
                v@,
                flags@,
                case,
                if span is Whole { Asks::Whole } else { Asks::Part },
                s@,
            ) {
                Some(found) => r == formal::said(found.len() > 0),
                None => false,
            },
            Err(why) => is_unanswered(why),
        },
)]
fn on_pattern(
    dialect: Dialect,
    flags: &str,
    span: Span,
    case: Case,
    s: &str,
    v: &str,
    budget: &Budget,
) -> Result<Truth, Ended> {
    let (whole, asks) = match span {
        Span::Whole => (true, Asks::Whole),
        Span::Part => (false, Asks::Part),
    };
    let of = needed(dialect, v, flags, case, asks, budget)?;
    let s = characters(s);
    let found = first(dialect, &of, &s, whole, budget)?;
    proof! {
        reveal(regex_matches);
        let m = regex_matches(dialect, v@, flags@, case, asks, s@);
        assert(m is Some);
        assert(m->0.len() == all_of(dialect, of, s@, whole).len());
        assert((found is Some) == (m->0.len() > 0));
    }
    Ok(said(found.is_some()))
}

/// The operators on texts but `regex`, where the first is folded already.
#[verus_spec(r =>
    requires
        op is Prefix || op is Suffix || op is Contains || op is Glob || op is Word,
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, asked: means::Op, s: Text|
                #[trigger] is_op(op, e, own, asked) && f@ == fold(case, s) ==> r
                    == #[trigger] formal::on_texts(e, own, asked, case, s, v@),
            Err(why) => searches(op) && is_unanswered(why),
        },
)]
fn on_folded(
    op: Operator<'_>,
    case: Case,
    f: &Vec<char>,
    v: &str,
    budget: &Budget,
) -> Result<Truth, Ended> {
    proof! { reveal(formal::on_texts); }
    let v = characters(v);
    let t = f.as_slice();
    if let Operator::Glob(wildcards) = op {
        let p = pieces(v.as_slice(), wildcards, case);
        return Ok(said(matches(t, &p)));
    }
    let w = folded(case, v.as_slice());
    let w = w.as_slice();
    proof! { assert(t@.skip(0) =~= t@); }
    Ok(said(match op {
        Operator::Prefix => starts_at(t, 0, w),
        Operator::Suffix => ends(t, w),
        Operator::Word(tokenizer, part) => has_as_word(tokenizer, part, t, w, budget)?,
        _ => contains(t, w),
    }))
}

/// The operators on texts.
#[verus_spec(r =>
    requires
        op is Prefix || op is Suffix || op is Contains || op is Glob || op is Regex
            || op is Word,
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, asked: means::Op|
                #[trigger] is_op(op, e, own, asked) ==> r == #[trigger] formal::on_texts(
                    e, own, asked, case, s@, v@),
            Err(why) => searches(op) && is_unanswered(why),
        },
)]
fn on_texts(
    op: Operator<'_>,
    case: Case,
    s: &str,
    v: &str,
    budget: &Budget,
) -> Result<Truth, Ended> {
    if let Operator::Regex(dialect, flags, span) = op {
        proof! { reveal(formal::on_texts); }
        return on_pattern(dialect, flags, span, case, s, v, budget);
    }
    let s = characters(s);
    let t = folded(case, s.as_slice());
    on_folded(op, case, &t, v, budget)
}

/// Whether a value is missing or an empty list.
#[verus_spec(r =>
    ensures
        r == (value_of(*of) is Missing || value_of(*of) == Means::List(Seq::empty())),
)]
fn is_nothing(of: &Value) -> bool {
    match of {
        Value::Missing => true,
        Value::List(all) => {
            proof! {
                if all@.len() == 0 {
                    assert(values_of(*all) =~= Seq::empty());
                }
                assert(values_of(*all).len() == all@.len());
            }
            all.is_empty()
        }
        _ => false,
    }
}

/// What both sides are converted to: under `auto` an operator on texts reads
/// them as text.
#[verus_spec(r =>
    ensures
        forall|e: Env, own: Map<Text, Text>, p: means::Test| #[trigger] is_of(by, e, own, p) ==> r == formal::conversion(
            p.op, taken_if(e, p.convert)),
)]
fn conversion_of(by: Comparison<'_>) -> Option<As> {
    match (by.op, by.convert) {
        (Operator::Eq | Operator::Lt | Operator::Le | Operator::Gt | Operator::Ge, to) => to,
        (_, Some(As::Auto)) => Some(As::Str),
        (_, to) => to,
    }
}

verus! {

/// A value whose letter case counts is folded to what it is.
proof fn lemma_as_it_is(v: Means)
    ensures
        formal_folded(Case::Exact, opentide_semantics::value::one(v))
            == opentide_semantics::value::one(v),
{
    lemma_one_twice(v);
}

} // verus!

/// Whether two values are the same as they are. Neither is copied.
#[verus_spec(r =>
    requires
        by.op is Eq,
        by.convert is None,
        by.case is Exact,
    ensures
        forall|e: Env, own: Map<Text, Text>, p: means::Test|
            #[trigger] is_of(by, e, own, p) ==> r == #[trigger] formal::compare(
                e, own, p, value_of(*a), value_of(*b)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
fn same(by: Comparison<'_>, a: &Value, b: &Value) -> Truth {
    proof! {
        lemma_as_it_is(value_of(*a));
        lemma_as_it_is(value_of(*b));
    }
    let (a, b) = (one(a), one(b));
    if is_nothing(a) || is_nothing(b) {
        return Truth::Unknown;
    }
    said(same_key(a, b))
}

verus! {

/// What the definition says of two values once they are converted.
pub open(crate) spec fn of_converted(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    a: Means,
    b: Means,
) -> Truth {
    let case = taken(e, p.case);
    match p.op {
        means::Op::Eq => formal::said(key(formal_folded(case, a)) == key(formal_folded(case, b))),
        means::Op::Lt | means::Op::Le | means::Op::Gt | means::Op::Ge => {
            let (x, y) = (key(formal_folded(case, a)), key(formal_folded(case, b)));
            if rank(x) != rank(y) {
                Truth::Unknown
            } else {
                let stands = keys(x, y);
                formal::said(
                    match p.op {
                        means::Op::Lt => stands is Before,
                        means::Op::Le => !(stands is After),
                        means::Op::Gt => stands is After,
                        _ => !(stands is Before),
                    },
                )
            }
        },
        _ => match (a, b) {
            (Means::Str(s), Means::Str(v)) => formal::on_texts(e, own, p.op, case, s, v),
            _ => Truth::False,
        },
    }
}

} // verus!

/// Two values, converted already.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        !(by.op is Cidr),
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_of(by, e, own, p) ==> r == of_converted(
                    e, own, p, value_of(*a), value_of(*b)),
            Err(why) => searches(by.op) && is_unanswered(why),
        },
)]
fn compare_converted(
    by: Comparison<'_>,
    a: &Value,
    b: &Value,
    budget: &Budget,
) -> Result<Truth, Ended> {
    Ok(match by.op {
        Operator::Eq => {
            let (a, b) = (fold_value(by.case, a), fold_value(by.case, b));
            said(same_key(&a, &b))
        }
        Operator::Lt | Operator::Le | Operator::Gt | Operator::Ge => {
            let (a, b) = (fold_value(by.case, a), fold_value(by.case, b));
            in_order(by.op, &a, &b)
        }
        _ => match (a, b) {
            (Value::Str(s), Value::Str(v)) => {
                on_texts(by.op, by.case, s.as_str(), v.as_str(), budget)?
            }
            _ => Truth::False,
        },
    })
}

/// The same as [`compare`], of values that are converted, folded or searched:
/// both are copied.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_of(by, e, own, p) ==> r == #[trigger] formal::compare(
                    e, own, p, value_of(*a), value_of(*b)),
            Err(why) => searches(by.op) && is_unanswered(why),
        },
)]
fn compare_copies(
    by: Comparison<'_>,
    a: &Value,
    b: &Value,
    budget: &Budget,
) -> Result<Truth, Ended> {
    let (a, b) = (one(a), one(b));
    if is_nothing(a) || is_nothing(b) {
        return Ok(Truth::Unknown);
    }
    if let Operator::Cidr = by.op {
        return Ok(within(a, b));
    }
    let Some((a, b)) = both(conversion_of(by), a, b) else {
        return Ok(Truth::Unknown);
    };
    compare_converted(by, &a, &b, budget)
}

/// One value with one other: `Unknown` when it is undecided.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_of(by, e, own, p) ==> r == #[trigger] formal::compare(
                    e, own, p, value_of(*a), value_of(*b)),
            Err(why) => searches(by.op) && is_unanswered(why),
        },
)]
pub(crate) fn compare_within(
    by: Comparison<'_>,
    a: &Value,
    b: &Value,
    budget: &Budget,
) -> Result<Truth, Ended> {
    if let (Operator::Eq, None, Case::Exact) = (by.op, by.convert, by.case) {
        return Ok(same(by, a, b));
    }
    compare_copies(by, a, b, budget)
}

/// The same, with the steps of one evaluation.
///
/// # Errors
///
/// Only an operator that searches for a regular expression fails, `regex` or
/// `word` with a pattern of the module's: for an expression that is not read,
/// that takes more steps, or that nests too deep.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_of(by, e, own, p) ==> r == #[trigger] formal::compare(
                    e, own, p, value_of(*a), value_of(*b)),
            Err(why) => searches(by.op) && is_unanswered(why),
        },
)]
pub fn compare(by: Comparison<'_>, a: &Value, b: &Value) -> Result<Truth, Ended> {
    compare_within(by, a, b, &Budget::new(DEFAULT_BUDGET))
}

/// The folded characters of a tested text, where an operator looks in them: so
/// that several values are looked for without a copy for each.
#[verus_spec(r =>
    ensures
        r matches Some(f) ==> is_ready(by, value_of(*tested), f@),
)]
pub(crate) fn ready(by: Comparison<'_>, tested: &Value) -> Option<Vec<char>> {
    match by.op {
        Operator::Prefix
        | Operator::Suffix
        | Operator::Contains
        | Operator::Glob(_)
        | Operator::Word(..) => {}
        _ => return None,
    }
    match by.convert {
        None | Some(As::Auto | As::Str) => {}
        _ => return None,
    }
    let Value::Str(s) = one(tested) else {
        return None;
    };
    let s = characters(s.as_str());
    Some(folded(by.case, s.as_slice()))
}

/// The same as [`compare`], with the tested text's characters where they are
/// ready.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        *f matches Some(f) ==> is_ready(by, value_of(*a), f@),
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_of(by, e, own, p) ==> r == #[trigger] formal::compare(
                    e, own, p, value_of(*a), value_of(*b)),
            Err(why) => searches(by.op) && is_unanswered(why),
        },
)]
pub(crate) fn compare_ready(
    by: Comparison<'_>,
    f: &Option<Vec<char>>,
    a: &Value,
    b: &Value,
    budget: &Budget,
) -> Result<Truth, Ended> {
    if let (Some(f), Value::Str(v)) = (f, one(b)) {
        proof! {
            lemma_one_twice(value_of(*a));
            lemma_one_twice(value_of(*b));
        }
        return on_folded(by.op, by.case, f, v.as_str(), budget);
    }
    compare_within(by, a, b, budget)
}
