//! What the index of Elasticsearch finds for a literal beside a field of a type,
//! for every language that asks it: a field reads a literal as one of its own
//! values, and a literal beside a field of a type that nobody gave is all that it
//! could be.
//!
//! Which number, date, address or version a text is, is defined in
//! [`crate::texts`].
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use opentide_semantics::env::{Env, Scope};
use opentide_semantics::form;
use opentide_semantics::formed::admits;
use opentide_semantics::function::type_name;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::number::{Operation, arithmetic};
use opentide_semantics::text::int_text;
use opentide_semantics::value::{Text, Value, listed};
use opentide_semantics::words::{Case, Wildcards};
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use crate::eql::value::{Literal, Reading};
use crate::esql::value::Ty;
use crate::form::{Constant, Term, Value as _};
use crate::index::Order;
use crate::made::plainly;
use crate::told::{one_meets, says_so, worth};

pub use crate::texts::address::{
    has_every_ipv4_in, is_address, mapped_to, odd, odd_address, own_address,
};
pub use crate::texts::number::{is_version, number_in};
pub use crate::texts::time::{date_in, is_dated, moves_in};

verus! {

/// A literal, as the query writes it.
pub ghost enum Written {
    /// `null`.
    Null,
    /// A text.
    Text(Text),
    /// A whole number.
    Int(int),
    /// Any other, as its bits and its text.
    Real(u64, Text),
    /// `true` or `false`.
    Bool(bool),
}

/// What a literal stands for beside a field.
pub ghost enum Stands {
    /// A value of the field's type.
    Value(Value),
    /// Every address of a network, or the one it is.
    Network(Text),
    /// Every time from one to another, that one left out.
    Span(int, int),
    /// The time of the run, moved by these: whether each is added, and its length.
    Moment(Seq<(bool, int)>),
    /// A time after every one a module can write, or before.
    Beyond(bool),
    /// A version, whose parts are compared as numbers.
    Version,
    /// Something Elasticsearch reads and nothing here does.
    Unread,
}

impl Literal {
    /// The literal that this is.
    pub open spec fn means(self) -> Written {
        match self {
            Literal::Null => Written::Null,
            Literal::Text(text) => Written::Text(text@),
            Literal::Int(n) => Written::Int(n as int),
            Literal::Real(x, text) => Written::Real(x.to_bits_spec(), text@),
            Literal::Bool(is) => Written::Bool(is),
        }
    }
}

/// It as a value of its own type.
pub open spec fn itself(of: Written) -> Value {
    match of {
        Written::Null => Value::Missing,
        Written::Text(text) => Value::Str(text),
        Written::Int(n) => Value::Int(n),
        Written::Real(bits, _) => Value::Real(bits),
        Written::Bool(is) => Value::Bool(is),
    }
}

/// The text a literal is to a field.
pub open spec fn text_of(of: Written) -> Text {
    match of {
        Written::Null => Seq::empty(),
        Written::Text(text) => text,
        Written::Real(_, text) => text,
        Written::Int(n) => int_text(n),
        Written::Bool(true) => "true"@,
        Written::Bool(false) => "false"@,
    }
}

/// `true` or `false`.
pub open spec fn boolean_in(text: Text) -> Option<bool> {
    if text == "true"@ {
        Some(true)
    } else if text == "false"@ {
        Some(false)
    } else {
        None
    }
}

/// The time a text stands for.
pub open spec fn time_in(text: Text) -> Stands {
    match moves_in(text) {
        Some(Some(moves)) => Stands::Moment(moves),
        Some(None) => Stands::Unread,
        None => match date_in(text) {
            Some(of) => of,
            None => Stands::Unread,
        },
    }
}

/// A whole number of milliseconds, as the time it is.
pub open spec fn millisecond(n: int) -> Option<Stands> {
    if -0x8000_0000_0000_0000 <= n * 1_000_000 <= 0x7fff_ffff_ffff_ffff {
        let from = n * 1_000_000;
        Some(
            Stands::Span(
                from,
                if from + 1_000_000 > 0x7fff_ffff_ffff_ffff {
                    0x7fff_ffff_ffff_ffff
                } else {
                    from + 1_000_000
                },
            ),
        )
    } else {
        None
    }
}

/// One or none, as some.
pub open spec fn some<T>(of: Option<T>) -> Seq<T> {
    match of {
        Some(of) => seq![of],
        None => Seq::empty(),
    }
}

/// Some where it is so.
pub open spec fn when<T>(is: bool, of: T) -> Seq<T> {
    if is {
        seq![of]
    } else {
        Seq::empty()
    }
}

/// What a literal stands for beside a field of a type.
pub open spec fn beside(of: Written, ty: Ty) -> Seq<Stands> {
    let text = text_of(of);
    let says = Stands::Value(Value::Str(text));
    let own = Stands::Value(itself(of));
    if of is Null {
        Seq::empty()
    } else {
        match ty {
            Ty::Text => seq![says],
            Ty::Int | Ty::Long | Ty::Double => seq![
                if !(of is Text) {
                    own
                } else {
                    match number_in(text) {
                        Some(n) => Stands::Value(n),
                        None => Stands::Unread,
                    }
                },
            ],
            Ty::Bool => seq![
                match boolean_in(text) {
                    Some(is) => Stands::Value(Value::Bool(is)),
                    None => Stands::Unread,
                },
            ],
            // "A whole number beside a date" is milliseconds.
            Ty::Time => seq![
                match of {
                    Written::Int(n) => match millisecond(n) {
                        Some(of) => of,
                        None => Stands::Unread,
                    },
                    _ => time_in(text),
                },
            ],
            Ty::Ip => seq![
                if is_address(text) {
                    Stands::Network(text)
                } else {
                    Stands::Unread
                },
            ],
            Ty::Version => seq![says, Stands::Version],
            Ty::Unknown => seq![says] + unknown_beside(of),
            _ => seq![own],
        }
    }
}

/// "Where a field's type is not known a value is read as each type it is one of (as
/// a time only where it has a month, or is a whole number of milliseconds later
/// than 1973: a year alone is far more often a number)."
pub open spec fn unknown_beside(of: Written) -> Seq<Stands> {
    let text = text_of(of);
    match of {
        Written::Text(_) => some(
            match number_in(text) {
                Some(n) => Some(Stands::Value(n)),
                None => None,
            },
        ) + some(
            match boolean_in(text) {
                Some(is) => Some(Stands::Value(Value::Bool(is))),
                None => None,
            },
        ) + when(is_dated(text), time_in(text)) + network_beside(text) + when(
            is_version(text),
            Stands::Version,
        ),
        _ => seq![Stands::Value(itself(of))] + some(
            match of {
                Written::Int(n) if n >= 100_000_000_000 => millisecond(n),
                _ => None,
            },
        ),
    }
}

/// The addresses of a text beside a field whose type nobody gave. A network that the index
/// reads as another than it is written, or refuses, only the index knows.
pub open spec fn network_beside(text: Text) -> Seq<Stands> {
    if is_address(text) {
        seq![Stands::Network(text)]
    } else {
        when(odd_address(text), Stands::Unread)
    }
}

/// The time of the run, moved.
pub open spec fn moved(now: Value, by: Seq<(bool, int)>) -> Value
    decreases by.len(),
{
    if by.len() == 0 {
        now
    } else {
        let (adds, length) = by.last();
        arithmetic(
            if adds {
                Operation::Add
            } else {
                Operation::Subtract
            },
            moved(now, by.drop_last()),
            Value::Duration(length),
        )
    }
}

/// Whether a reading that is made is this one.
#[verifier::opaque_outside_module]
pub open spec fn stands(made: Reading, of: Stands) -> bool {
    match made {
        Reading::Value(x) => of matches Stands::Value(v) && !(v is List) && !(v is Missing)
            && plainly(x.formal()) && forall|w: World, at: Scope| #[trigger] worth(w, x, at, v),
        Reading::Network(text) => of == Stands::Network(text@),
        Reading::Span(from, to) => of == Stands::Span(from as int, to as int),
        Reading::Moment(x) => of matches Stands::Moment(by) && plainly(x.formal()) && forall|
            w: World,
            at: Scope,
        | #[trigger]
            worth(w, x, at, moved(Value::Time(w.run.now), by)),
        Reading::Beyond(after) => of == Stands::Beyond(after),
        Reading::Version => of is Version,
        Reading::Unread => of is Unread,
    }
}

/// Whether some readings are these.
pub open spec fn all_stand(made: Seq<Reading>, of: Seq<Stands>) -> bool {
    made.len() == of.len() && forall|i: int|
        0 <= i < made.len() ==> stands(#[trigger] made[i], of[i])
}

/// Whether some value of a field is so.
pub open spec fn some_value(v: Value, is: spec_fn(Value) -> bool) -> bool {
    !(v is Missing) && exists|i: int| 0 <= i < listed(v).len() && is(#[trigger] listed(v)[i])
}

/// To be of a type and so.
pub open spec fn typed(kind: Text, is: spec_fn(Value) -> bool) -> spec_fn(Value) -> bool {
    |one: Value| type_name(one) == kind && is(one)
}

/// Whether some value of a field has a type and is so.
pub open spec fn of_type(v: Value, kind: Text, is: spec_fn(Value) -> bool) -> bool {
    some_value(v, typed(kind, is))
}

/// To be what the index answers beside a literal.
pub open spec fn asked(e: Env, sign: Text, literal: Value) -> spec_fn(Value) -> bool {
    |one: Value| says_so(e, sign, seq![one, literal])
}

/// To be anything.
pub open spec fn anything() -> spec_fn(Value) -> bool {
    |one: Value| true
}

/// Whether a value is beside another as an operator says.
pub open spec fn compared(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    v: Value,
    other: Value,
) -> bool {
    one_meets(e, own, op, Case::Exact, v, seq![other])
}

/// To be from one time to another, that one left out.
pub open spec fn within(e: Env, own: Map<Text, Text>, from: int, to: int) -> spec_fn(
    Value,
) -> bool {
    |one: Value|
        compared(e, own, means::Op::Ge, one, Value::Time(from)) && compared(
            e,
            own,
            means::Op::Lt,
            one,
            Value::Time(to),
        )
}

/// The values that a literal only the index reads is asked of, where nobody gave the
/// type: addresses beside a network, and times beside any other.
pub open spec fn asked_of(literal: Value) -> Text {
    if literal matches Value::Str(text) && odd_address(text) {
        "ip"@
    } else {
        "time"@
    }
}

/// What the index is asked of a field beside a literal it alone reads.
pub open spec fn index_asked(e: Env, sign: Text, v: Value, ty: Ty, literal: Value) -> bool {
    if ty is Unknown {
        of_type(v, asked_of(literal), asked(e, sign, literal))
    } else {
        says_so(e, sign, seq![v, literal])
    }
}

/// The networks a module names for some: each as it is written plainly, an IPv4
/// one also as the IPv6 one it maps to, which Elasticsearch takes for the same, and
/// every IPv4 address where an IPv6 network has every one it maps to.
pub open spec fn networks(of: Seq<Text>) -> Seq<Text> {
    let own = with_mapped(of.map_values(|one: Text| own_address(one)));
    if exists|i: int| 0 <= i < own.len() && has_every_ipv4_in(#[trigger] own[i]) {
        own.push("0.0.0.0/0"@)
    } else {
        own
    }
}

/// Some networks, each followed by the one of IPv6 it maps to where it is of IPv4.
pub open spec fn with_mapped(of: Seq<Text>) -> Seq<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        with_mapped(of.drop_last()).push(of.last()) + some(mapped_to(of.last()))
    }
}

/// Some texts as values.
pub open spec fn texts(of: Seq<Text>) -> Seq<Value> {
    of.map_values(|one: Text| Value::Str(one))
}

/// To be an address of one of some networks.
pub open spec fn in_some(e: Env, own: Map<Text, Text>, of: Seq<Text>) -> spec_fn(Value) -> bool {
    |one: Value| one_meets(e, own, means::Op::Cidr, Case::Exact, one, texts(networks(of)))
}

/// Whether a value is an address of one of some networks; only an address is,
/// where a field may hold texts too.
pub open spec fn in_one_of(
    e: Env,
    own: Map<Text, Text>,
    v: Value,
    of: Seq<Text>,
    addresses: bool,
) -> bool {
    if addresses {
        in_some(e, own, of)(v)
    } else {
        of_type(v, "ip"@, in_some(e, own, of))
    }
}

/// Whether a value of a field is one that a reading of a literal is of.
pub open spec fn is_one(
    e: Env,
    own: Map<Text, Text>,
    v: Value,
    ty: Ty,
    literal: Value,
    of: Stands,
) -> bool {
    match of {
        Stands::Value(one) => compared(e, own, means::Op::Eq, v, one),
        Stands::Network(text) => in_one_of(e, own, v, seq![text], ty is Ip),
        // "A date for all the time it names."
        Stands::Span(from, to) => some_value(v, within(e, own, from, to)),
        Stands::Version | Stands::Beyond(_) => false,
        Stands::Moment(_) | Stands::Unread => index_asked(e, "=="@, v, ty, literal),
    }
}

/// Whether a value of a field is one that a literal stands for.
pub open spec fn is_literal(
    e: Env,
    own: Map<Text, Text>,
    v: Value,
    ty: Ty,
    literal: Value,
    of: Seq<Stands>,
) -> bool {
    exists|i: int| 0 <= i < of.len() && is_one(e, own, v, ty, literal, #[trigger] of[i])
}

/// The test of an order.
pub open spec fn op_of(order: Order) -> means::Op {
    match order {
        Order::Lt => means::Op::Lt,
        Order::Le => means::Op::Le,
        Order::Gt => means::Op::Gt,
        Order::Ge => means::Op::Ge,
    }
}

/// How a query writes it.
pub open spec fn sign_of(order: Order) -> Text {
    match order {
        Order::Lt => "<"@,
        Order::Le => "<="@,
        Order::Gt => ">"@,
        Order::Ge => ">="@,
    }
}

/// Whether a value of a field is before or after what a reading of a literal is.
pub open spec fn is_beside(
    e: Env,
    own: Map<Text, Text>,
    now: Value,
    v: Value,
    ty: Ty,
    order: Order,
    literal: Value,
    of: Stands,
) -> bool {
    let is = |op: means::Op, other: Value| compared(e, own, op, v, other);
    let sign = sign_of(order);
    match of {
        Stands::Value(one) => is(op_of(order), one),
        Stands::Moment(by) => is(op_of(order), moved(now, by)),
        // "A date is its first moment beside `<` and `>=` and its last beside `>`
        // and `<=`."
        Stands::Span(from, to) => match order {
            Order::Lt => is(means::Op::Lt, Value::Time(from)),
            Order::Le => is(means::Op::Lt, Value::Time(to)),
            Order::Gt => is(means::Op::Ge, Value::Time(to)),
            Order::Ge => is(means::Op::Ge, Value::Time(from)),
        },
        // Every time is before one after them all.
        Stands::Beyond(after) => after == (order is Lt || order is Le) && of_type(
            v,
            "time"@,
            anything(),
        ),
        Stands::Network(_) if ty is Unknown => of_type(v, "ip"@, asked(e, sign, literal)),
        Stands::Unread => index_asked(e, sign, v, ty, literal),
        Stands::Network(_) => says_so(e, sign, seq![v, literal]),
        Stands::Version => false,
    }
}

/// The same of all that a literal stands for. Where it may be a version, the index
/// says whether the field is one, for which it is asked whole.
pub open spec fn is_ranged(
    e: Env,
    own: Map<Text, Text>,
    now: Value,
    v: Value,
    ty: Ty,
    order: Order,
    literal: Value,
    of: Seq<Stands>,
    as_version: bool,
) -> bool {
    let plain = exists|i: int|
        0 <= i < of.len() && is_beside(e, own, now, v, ty, order, literal, #[trigger] of[i]);
    let version = exists|i: int| 0 <= i < of.len() && #[trigger] of[i] is Version;
    if version && (ty is Version || as_version) {
        says_so(e, sign_of(order), seq![v, literal])
    } else {
        plain
    }
}

} // verus!
