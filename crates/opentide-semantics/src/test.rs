//! Tests: one value compared with others (specs/mir.md, "Predicates").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::address::read_network;
use crate::env::Env;
#[cfg(verus_keep_ghost)]
use crate::env::{taken, taken_if};
#[cfg(verus_keep_ghost)]
use crate::json::as_text;
use crate::module::{Op, Test};
#[cfg(verus_keep_ghost)]
use crate::number::{cast, number};
use crate::text::*;
use crate::truth::Truth;
#[cfg(verus_keep_ghost)]
use crate::truth::{all, any, not};
use crate::value::*;
use crate::words::*;

verus! {

/// Whether one of some values is the same as this one.
pub open spec fn has_key(items: Seq<Value>, v: Value) -> bool {
    exists|i: int| 0 <= i < items.len() && key(#[trigger] items[i]) == key(v)
}

/// A truth value of a condition.
pub open spec fn said(b: bool) -> Truth {
    if b {
        Truth::True
    } else {
        Truth::False
    }
}

/// Both sides "converted first, as `cast` does"; `None` when one does not.
/// "`auto` (SPL) compares as numbers when both sides read as numbers, else as
/// text."
pub open spec fn converted(to: Option<As>, a: Value, b: Value) -> Option<(Value, Value)> {
    let both = |x: Value, y: Value|
        if x is Missing || y is Missing {
            None
        } else {
            Some((x, y))
        };
    let to_kind = |k: Kind| both(cast(a, k, None, Fraction::Cut), cast(b, k, None, Fraction::Cut));
    let as_texts = match (as_text(a), as_text(b)) {
        (Some(x), Some(y)) => Some((Value::Str(x), Value::Str(y))),
        _ => None,
    };
    let as_numbers = match (number(a), number(b)) {
        (Some(x), Some(y)) => Some((x, y)),
        _ => None,
    };
    match to {
        None => Some((a, b)),
        Some(As::Auto) => if as_numbers is Some {
            as_numbers
        } else {
            as_texts
        },
        Some(As::Number) => match (as_number(a), as_number(b)) {
            (Some(x), Some(y)) => Some((x, y)),
            _ => None,
        },
        Some(As::Str) => as_texts,
        Some(As::Bool) => to_kind(Kind::Bool),
        Some(As::Time) => to_kind(Kind::Time),
        Some(As::Ip) => to_kind(Kind::Ip),
    }
}

/// A value as a number, a boolean being 1 or 0.
pub open spec fn as_number(v: Value) -> Option<Value> {
    match one(v) {
        Value::Bool(b) => Some(
            Value::Int(
                if b {
                    1
                } else {
                    0
                },
            ),
        ),
        _ => number(v),
    }
}

/// Whether an operator is one on values, and not on texts.
pub open spec fn on_values(op: Op) -> bool {
    op is Eq || op is Lt || op is Le || op is Gt || op is Ge
}

/// The conversion an operator asks for: "under `auto` these operators read
/// both sides as text, also where both read as numbers".
pub open spec fn conversion(op: Op, to: Option<As>) -> Option<As> {
    if to == Some(As::Auto) && !on_values(op) {
        Some(As::Str)
    } else {
        to
    }
}

/// The value with a text's letter case folded.
pub open spec fn folded(case: Case, v: Value) -> Value {
    match one(v) {
        Value::Str(s) => Value::Str(fold(case, s)),
        v => v,
    }
}

/// "The address is in the network; an address without a prefix length is a
/// network of one."
pub open spec fn in_network(address: Value, network: Value) -> Truth {
    let read = |v: Value|
        match one(v) {
            Value::Ip(six, n) => Some((six, n, None::<nat>)),
            Value::Str(s) => read_network(s),
            _ => None,
        };
    match (read(address), read(network)) {
        (Some((six, n, None)), Some((net_six, net, prefix))) => {
            let whole: nat = if net_six {
                128
            } else {
                32
            };
            let prefix = match prefix {
                Some(p) => p,
                None => whole,
            };
            if prefix > whole {
                Truth::Unknown
            } else {
                let size = two_to((whole - prefix) as nat);
                said(six == net_six && n / size == net / size)
            }
        },
        _ => Truth::Unknown,
    }
}

/// One value with one other: `Unknown` when it is undecided. "A comparison is
/// **undecided** when a side is `missing`, an empty list or does not convert,
/// or when an order is asked between types that have none."
pub open spec fn compare(e: Env, own: Map<Text, Text>, p: Test, a: Value, b: Value) -> Truth {
    let case = taken(e, p.case);
    let (a, b) = (one(a), one(b));
    if a is Missing || b is Missing || a == Value::List(Seq::empty()) || b == Value::List(
        Seq::empty(),
    ) {
        Truth::Unknown
    } else if p.op is Cidr {
        in_network(a, b)
    } else {
        match converted(conversion(p.op, taken_if(e, p.convert)), a, b) {
            None => Truth::Unknown,
            Some((a, b)) => match p.op {
                Op::Eq => said(key(folded(case, a)) == key(folded(case, b))),
                Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                    let (x, y) = (key(folded(case, a)), key(folded(case, b)));
                    if rank(x) != rank(y) {
                        Truth::Unknown
                    } else {
                        let stands = keys(x, y);
                        said(
                            match p.op {
                                Op::Lt => stands is Before,
                                Op::Le => !(stands is After),
                                Op::Gt => stands is After,
                                _ => !(stands is Before),
                            },
                        )
                    }
                },
                // "Without `as`, a value of another type never matches: the
                // comparison is false, not undecided."
                _ => match (a, b) {
                    (Value::Str(s), Value::Str(v)) => on_texts(e, own, p.op, case, s, v),
                    _ => Truth::False,
                },
            },
        }
    }
}

/// The operators on texts.
#[verifier::opaque_outside_module]
pub open spec fn on_texts(
    e: Env,
    own: Map<Text, Text>,
    op: Op,
    case: Case,
    s: Text,
    v: Text,
) -> Truth {
    let (t, w) = (fold(case, s), fold(case, v));
    match op {
        Op::Prefix => said(starts(t, w)),
        Op::Suffix => said(ends(t, w)),
        Op::Contains => said(contains(t, w)),
        Op::Glob(wildcards) => said(glob(t, pieces(v, taken(e, wildcards), case))),
        Op::Regex(dialect, flags, span) => match regex_matches(
            taken(e, dialect),
            v,
            flags,
            case,
            if taken(e, span) is Whole {
                Asks::Whole
            } else {
                Asks::Part
            },
            s,
        ) {
            Some(found) => said(found.len() > 0),
            None => Truth::Unknown,
        },
        Op::Word(tokenizer, part) => said(has_word(own, taken(e, tokenizer), taken(e, part), t, w)),
        _ => Truth::Unknown,
    }
}

/// "A list among `values` stands for its elements." An empty one has none to
/// stand for: it stays a list, with which no comparison is decided, and "is
/// not" `missing`.
pub open spec fn stands_for(v: Value) -> Seq<Value> {
    match one(v) {
        Value::List(items) => if items.len() == 0 {
            seq![Value::List(items)]
        } else {
            items.map_values(|v: Value| one(v))
        },
        v => seq![v],
    }
}

/// What a test compares with: a list stands for its elements ([`stands_for`]),
/// "except that it too is `missing` under `single` and one value under
/// `whole`".
pub open spec fn compared_with(values: Seq<Value>, how: Elements) -> Seq<Value> {
    match how {
        Elements::Whole => values.map_values(|v: Value| one(v)),
        Elements::Single => values.map_values(
            |v: Value|
                match one(v) {
                    Value::List(items) => if items.len() == 0 {
                        Value::List(items)
                    } else {
                        Value::Missing
                    },
                    v => v,
                },
        ),
        _ => values.map_values(|v: Value| stands_for(v)).flatten(),
    }
}

/// What a test compares with, one value after the others.
pub proof fn lemma_compared_push(values: Seq<Value>, last: Value, how: Elements)
    ensures
        compared_with(values.push(last), how) == compared_with(values, how) + compared_with(
            seq![last],
            how,
        ),
        compared_with(Seq::empty(), how) == Seq::<Value>::empty(),
{
    let with = compared_with(values, how) + compared_with(seq![last], how);
    match how {
        Elements::Whole | Elements::Single => {
            assert(compared_with(values.push(last), how) =~= with);
            assert(compared_with(Seq::empty(), how) =~= Seq::<Value>::empty());
        },
        _ => {
            let each = |v: Value| stands_for(v);
            lemma_compared_alone(last);
            assert(values.push(last).map_values(each) =~= values.map_values(each).push(each(last)));
            values.map_values(each).lemma_flatten_push(each(last));
            assert(Seq::<Value>::empty().map_values(each) =~= Seq::<Seq<Value>>::empty());
            assert(Seq::<Seq<Value>>::empty().flatten() =~= Seq::<Value>::empty());
        },
    }
}

/// What a test compares with has something for each value.
pub proof fn lemma_compared_some(values: Seq<Value>, how: Elements)
    ensures
        compared_with(values, how).len() == 0 <==> values.len() == 0,
{
    if values.len() == 0 {
        lemma_compared_push(values, Value::Missing, how);
        assert(values =~= Seq::empty());
    } else {
        lemma_compared_push(values.drop_last(), values.last(), how);
        lemma_compared_alone(values.last());
        assert(values.drop_last().push(values.last()) =~= values);
    }
}

/// One value is compared as what it stands for.
pub proof fn lemma_compared_alone(v: Value)
    ensures
        compared_with(seq![v], Elements::Any) == stands_for(v),
        compared_with(seq![v], Elements::All) == stands_for(v),
{
    let all = seq![v].map_values(|v: Value| stands_for(v));
    assert(all =~= seq![stands_for(v)]);
    all.lemma_flatten_singleton();
}

/// Values that are no lists of several are each compared as the one value they
/// are.
pub proof fn lemma_compared_ones(values: Seq<Value>, how: Elements)
    requires
        forall|i: int| 0 <= i < values.len() ==> !(one(#[trigger] values[i]) is List),
    ensures
        compared_with(values, how) == values.map_values(|v: Value| one(v)),
    decreases values.len(),
{
    let ones = values.map_values(|v: Value| one(v));
    if values.len() == 0 {
        lemma_compared_push(values, Value::Missing, how);
        assert(values =~= Seq::empty());
        assert(ones =~= Seq::empty());
    } else {
        let (less, last) = (values.drop_last(), values.last());
        assert(!(one(values[values.len() - 1]) is List));
        assert forall|i: int| 0 <= i < less.len() implies !(one(#[trigger] less[i]) is List) by {
            assert(less[i] == values[i]);
        }
        lemma_compared_ones(less, how);
        lemma_compared_push(less, last, how);
        lemma_compared_alone(last);
        assert(less.push(last) =~= values);
        assert(compared_with(seq![last], how) =~= seq![one(last)]);
        assert(less.map_values(|v: Value| one(v)) + seq![one(last)] =~= ones);
    }
}

/// So values that are no lists are compared as they stand.
pub proof fn lemma_compared_plain(values: Seq<Value>, how: Elements)
    requires
        forall|i: int| 0 <= i < values.len() ==> !((#[trigger] values[i]) is List),
    ensures
        compared_with(values, how) == values,
{
    assert forall|i: int| 0 <= i < values.len() implies one(#[trigger] values[i]) == values[i] by {}
    lemma_compared_ones(values, how);
    assert(values.map_values(|v: Value| one(v)) =~= values);
}

/// What is tested: "a list of several that counts as `missing` under `single`
/// is".
pub open spec fn tested_as(tested: Value, how: Elements) -> Value {
    match (one(tested), how) {
        (Value::List(items), Elements::Single) if items.len() > 0 => Value::Missing,
        (v, _) => v,
    }
}

/// A test's value. "Undecided comparisons combine as unknown under `match` and
/// `elements`, so one that cannot change the result does not matter."
#[verifier::opaque_outside_module]
pub open spec fn test(
    e: Env,
    own: Map<Text, Text>,
    p: Test,
    tested: Value,
    values: Seq<Value>,
) -> Truth {
    let how = taken(e, p.elements);
    let tested = tested_as(tested, how);
    let against = compared_with(values, how);
    let matching = |t: Value|
        {
            let each = against.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    // "Both sides are `missing`."
    if tested is Missing && exists|i: int|
        0 <= i < against.len() && (#[trigger] against[i]) is Missing {
        let missing = taken(e, p.both_missing);
        missing
    } else {
        let out = match (tested, how) {
            // "With none, there is nothing to compare: `any` is false and `all`
            // true, whatever the tested value is."
            _ if against.len() == 0 => matching(tested),
            (Value::List(items), Elements::Any) if items.len() > 0 => any(
                items.map_values(matching),
            ),
            (Value::List(items), Elements::All) if items.len() > 0 => all(
                items.map_values(matching),
            ),
            (Value::List(items), Elements::Any | Elements::All) => Truth::Unknown,
            _ => matching(tested),
        };
        if out is Unknown {
            taken(e, p.missing)
        } else if taken(e, p.negated) {
            not(out)
        } else {
            out
        }
    }
}

} // verus!
