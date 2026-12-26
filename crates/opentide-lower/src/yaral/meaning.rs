//! What a condition and a value of a YARA-L query mean, apart from their
//! lowering: the answers of the profile (`data/catalogs/yaral/mir/*.toml`) and
//! of Google's pages (`docs.cloud.google.com/chronicle/docs/`) as definitions.
//!
//! [`holds`] says whether a condition holds and [`value`] what an expression is,
//! of an [`asked::Asked`]. Both are total. A part that no page gives a meaning
//! is the module's box, which is told what the part reads and its text.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide, modulo};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, read_time, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys, one, rank, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind, Least, Operator, Part, Path, Sign, Within};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use asked::{Asked, From, Typing};
#[cfg(verus_keep_ghost)]
use fields::{
    column_value, field_key, field_value, grouped_list, grouped_names, is_list, path_type, whole,
    zero,
};
#[cfg(verus_keep_ghost)]
use functions::{call_value, folding, found_in, search_ignores, text_of};

pub mod asked;
pub mod facts;
pub mod fields;
pub mod functions;
pub mod stages;

verus! {

/// How deep a part may be in a condition or a value: a limit of ours, not the
/// vendor's. What is deeper is a box.
pub spec const DEPTH: nat = 10;

/// The text of the query at a place, which a box is told.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

/// What a variable that is no event holds.
pub open spec fn held(q: Asked, name: Text) -> Value {
    if q.held.dom().contains(name) {
        q.held[name]
    } else {
        Value::Missing
    }
}

/// What `#name` is.
pub open spec fn counted(q: Asked, name: Text) -> Value {
    if q.counts.dom().contains(name) {
        q.counts[name]
    } else {
        Value::Missing
    }
}

/// Whether `$name` holds as a test: "`$var` // equivalent to `#var > 0`"
/// (condition syntax) where it is counted; for an event variable, whether there
/// is an event; else whether it is `true`.
pub open spec fn exists_named(q: Asked, name: Text) -> bool {
    if q.counts.dom().contains(name) {
        match one(q.counts[name]) {
            Value::Int(n) => n > 0,
            _ => false,
        }
    } else if q.of.dom().contains(name) {
        q.of[name].there
    } else {
        one(held(q, name)) == Value::Bool(true)
    }
}

/// What a part reads, for a box: each field, column, variable and count in it,
/// in the order written, and the list behind `any` or `all`. The column that
/// `in` looks in is not one.
pub open spec fn told(q: Asked, part: Part) -> Seq<Value>
    decreases part,
{
    match part.is {
        Kind::Field(path) => seq![field_value(q, path)],
        Kind::Column(table, name) => seq![column_value(q, table@, name@)],
        Kind::Variable(name) => seq![held(q, name@)],
        Kind::Count(name) => seq![counted(q, name@)],
        Kind::Each(_, of) => match of.is {
            Kind::Field(path) => seq![Value::List(whole(q, path))],
            _ => Seq::empty(),
        },
        Kind::And(parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    told(q, parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Or(parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    told(q, parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Of(_, parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    told(q, parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::If(parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    told(q, parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Array(parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    told(q, parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Broken(parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    told(q, parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Deep(parts, _) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    told(q, parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Not(of) => told(q, *of),
        Kind::Minus(of) => told(q, *of),
        Kind::Compare(a, _, b, _) => told(q, *a) + told(q, *b),
        Kind::In(a, _, _, _) => told(q, *a),
        Kind::Math(first, rest) => told(q, *first) + Seq::new(
            rest@.len(),
            |i: int|
                if 0 <= i < rest@.len() {
                    told(q, rest@[i].1)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Call(call) => Seq::new(
            call.args@.len(),
            |i: int|
                if 0 <= i < call.args@.len() {
                    match call.args@[i].value {
                        Some(of) => told(q, of),
                        None => Seq::empty(),
                    }
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Write(write) => Seq::new(
            write.args@.len(),
            |i: int|
                if 0 <= i < write.args@.len() {
                    match write.args@[i].value {
                        Some(of) => told(q, of),
                        None => Seq::empty(),
                    }
                } else {
                    Seq::empty()
                },
        ).flatten(),
        _ => Seq::empty(),
    }
}

/// The module's box for a part: the vendor's own answer, told what the part
/// reads and then its text.
pub open spec fn boxed(q: Asked, part: Part) -> Value {
    (q.said)("yaral"@, told(q, part).push(Value::Str(source_at(q.query, part.at))))
}

/// Whether a box for a part answers that it holds.
pub open spec fn box_holds(q: Asked, part: Part) -> bool {
    one(boxed(q, part)) == Value::Bool(true)
}

/// Whether a part is a test by its kind.
pub open spec fn is_boolean(kind: Kind) -> bool {
    kind is And || kind is Or || kind is Not || kind is Compare || kind is In || kind is Of
}

/// The `any` and `all` in an expression, up to the next test inside it.
pub open spec fn eaches(part: Part) -> Seq<Part>
    decreases part,
{
    match part.is {
        Kind::Each(_, _) => seq![part],
        Kind::Call(call) => Seq::new(
            call.args@.len(),
            |i: int|
                if 0 <= i < call.args@.len() {
                    match call.args@[i].value {
                        Some(of) => eaches(of),
                        None => Seq::empty(),
                    }
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Math(first, rest) => eaches(*first) + Seq::new(
            rest@.len(),
            |i: int|
                if 0 <= i < rest@.len() {
                    eaches(rest@[i].1)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Minus(of) => eaches(*of),
        Kind::Array(parts) => Seq::new(
            parts@.len(),
            |i: int|
                if 0 <= i < parts@.len() {
                    eaches(parts@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        _ => Seq::empty(),
    }
}

/// The `any` and `all` of one test.
pub open spec fn eaches_of(test: Part) -> Seq<Part> {
    match test.is {
        Kind::Compare(a, _, b, _) => eaches(*a) + eaches(*b),
        Kind::In(a, _, _, _) => eaches(*a),
        _ => eaches(test),
    }
}

/// The list that `any` or `all` of a path goes over. "No page says what `any`
/// and `all` give on a repeated field with no element" (profile, open
/// `empty_list`): the list is empty, or has the field's zero value.
pub open spec fn each_list(q: Asked, path: Path) -> Seq<Value> {
    let list = whole(q, path);
    if list.len() == 0 && crate::told::second(q.env, "yaral:empty_list"@) {
        seq![zero(q, path_type(q, path))]
    } else {
        list
    }
}

/// The type that the schema or the query gives an expression.
pub open spec fn typing(q: Asked, part: Part) -> Typing {
    match part.is {
        Kind::Field(path) => path_type(q, path),
        Kind::Each(_, of) => match of.is {
            Kind::Field(path) => path_type(q, path),
            _ => Typing::Unknown,
        },
        Kind::Variable(name) => if q.typed.dom().contains(name@) {
            q.typed[name@]
        } else {
            Typing::Unknown
        },
        _ => Typing::Unknown,
    }
}

/// Whether a comparison of two sides ignores letter case: "`nocase` ignores case
/// in a string or regular expression comparison and not in an enum comparison";
/// a search ignores it by its own setting (profile, "letter case").
pub open spec fn ignores_case(q: Asked, nocase: bool, a: Typing, b: Typing) -> bool {
    !(a is Enum) && !(b is Enum) && (nocase || search_ignores(q))
}

/// `=` of two values: the whole value (profile, "words"). What is missing equals
/// nothing.
pub open spec fn equal(q: Asked, a: Value, b: Value, ignoring_case: bool) -> bool {
    let (a, b) = (one(a), one(b));
    if a is Missing || b is Missing {
        false
    } else if ignoring_case && a is Str && b is Str {
        fold(folding(q), a->Str_0) == fold(folding(q), b->Str_0)
    } else {
        key(a) == key(b)
    }
}

/// `<`, `<=`, `>` and `>=` of two values of one kind; no other two stand in an
/// order.
pub open spec fn ordered(a: Value, b: Value, sign: Sign) -> bool {
    let (x, y) = (key(one(a)), key(one(b)));
    !(one(a) is Missing) && !(one(b) is Missing) && rank(x) == rank(y) && match sign {
        Sign::Lt => keys(x, y) is Before,
        Sign::Le => !(keys(x, y) is After),
        Sign::Gt => keys(x, y) is After,
        Sign::Ge => !(keys(x, y) is Before),
        _ => false,
    }
}

/// A text beside a window's bound, as the time it is: "bounds of a stage's
/// window are seconds". The offset may be written `+00`.
pub open spec fn instant(bound: Value, text: Value) -> Value {
    match text {
        Value::Str(written) => {
            let full = if written.len() > 3 && written.skip(written.len() - 3) == "+00"@ {
                written + ":00"@
            } else {
                written
            };
            match read_time(full) {
                Some(at) => if bound is Int {
                    Value::Int(at / second())
                } else {
                    Value::Time(at)
                },
                None => text,
            }
        },
        _ => text,
    }
}

/// Whether a value is in one value of a list, as `in` compares.
pub open spec fn member(
    q: Asked,
    within: Within,
    value: Value,
    of: Value,
    ignoring_case: bool,
) -> bool {
    match within {
        Within::Plain => equal(q, value, of, ignoring_case),
        Within::Regex => found_in(q, text_of(of), value, ignoring_case),
        Within::Cidr => in_network(value, of) == Truth::True,
    }
}

/// How `in` compares with a column of a data table: "`in` tests a column of a
/// data table for equality, or as networks or patterns where the table gives
/// the column that type, which the query does not say" (profile, open
/// `column_type`).
pub open spec fn column_within(q: Asked, within: Within) -> Within {
    if within == Within::Plain {
        if (q.env.opened)("yaral:column_type"@).nth == 1 {
            Within::Cidr
        } else if (q.env.opened)("yaral:column_type"@).nth == 2 {
            Within::Regex
        } else {
            Within::Plain
        }
    } else {
        within
    }
}

/// Whether a value is in a list or in a column: in one of their values.
pub open spec fn found_among(
    q: Asked,
    within: Within,
    value: Value,
    among: Kind,
    ignoring_case: bool,
) -> Option<bool> {
    match among {
        Kind::List(name) => Some(
            exists|i: int|
                0 <= i < (q.env.references)(name@).len() && member(
                    q,
                    within,
                    value,
                    value_at(#[trigger] (q.env.references)(name@)[i], "value"@),
                    ignoring_case,
                ),
        ),
        Kind::Column(table, column) => Some(
            exists|i: int|
                0 <= i < (q.env.references)(table@).len() && member(
                    q,
                    column_within(q, within),
                    value,
                    value_at(#[trigger] (q.env.references)(table@)[i], column@),
                    ignoring_case,
                ),
        ),
        _ => None,
    }
}

/// The fields of a side that is a grouped field of a search.
pub open spec fn grouped_side(q: Asked, part: Part) -> Option<Seq<Text>> {
    match part.is {
        Kind::Word(name) => if q.search {
            grouped_names(name@)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a part is the empty text.
pub open spec fn is_empty_text(part: Part) -> bool {
    part.is matches Kind::Text(texts) && texts@.len() == 1 && texts@[0]@.len() == 0
}

/// Whether some value of some field of a grouped field equals a value, or a
/// pattern is found in it.
pub open spec fn grouped_holds(
    q: Asked,
    names: Seq<Text>,
    other: Value,
    pattern: bool,
    ignoring_case: bool,
) -> bool {
    exists|i: int, j: int|
        0 <= i < names.len() && 0 <= j < grouped_list(q, names[i]).len() && if pattern {
            found_in(q, text_of(other), #[trigger] grouped_list(q, names[i])[j], ignoring_case)
        } else {
            equal(q, grouped_list(q, names[i])[j], other, ignoring_case)
        }
}

/// Whether a path stands without a variable where the query has event variables:
/// the profile's box "bare field beside an event variable".
pub open spec fn bare_beside_events(q: Asked, path: Path) -> bool {
    path.of@.len() == 0 && exists|name: Text|
        #[trigger] q.of.dom().contains(name) && name.len() > 0 && (q.of[name].from is Events
            || q.of[name].from is Graph || q.of[name].from is Detections)
}

/// What a field is here: of a group, what `match` names; of an event, what its
/// copy has.
pub open spec fn field_here(q: Asked, path: Path, part: Part) -> Value {
    if q.grouped {
        if q.fields.dom().contains(field_key(path)) {
            q.fields[field_key(path)]
        } else {
            boxed(q, part)
        }
    } else if bare_beside_events(q, path) || !path.known {
        boxed(q, part)
    } else {
        field_value(q, path)
    }
}

/// One operator of arithmetic. A division is one of real numbers.
pub open spec fn applied(operator: Operator, a: Value, b: Value) -> Value {
    match operator {
        Operator::Add => arithmetic(Operation::Add, a, b),
        Operator::Subtract => arithmetic(Operation::Subtract, a, b),
        Operator::Multiply => arithmetic(Operation::Multiply, a, b),
        Operator::Divide => divide(a, b, Quotient::Real),
        Operator::Modulo => modulo(a, b, Whole::Truncate),
    }
}

/// A chain of arithmetic, from the left.
pub open spec fn calculated(first: Value, rest: Seq<(Operator, Value)>) -> Value
    decreases rest.len(),
{
    if rest.len() == 0 {
        first
    } else {
        applied(rest.last().0, calculated(first, rest.drop_last()), rest.last().1)
    }
}

/// How many of some answers are `true`.
pub open spec fn tally(answers: Seq<bool>) -> nat
    decreases answers.len(),
{
    if answers.len() == 0 {
        0
    } else {
        tally(answers.drop_last()) + if answers.last() {
            1nat
        } else {
            0nat
        }
    }
}

/// Whether so many of a list are enough: `0 of` is always true, and more than
/// there are parts never (profile, "any of [..]").
pub open spec fn enough(least: Least, found: nat, of: nat) -> bool {
    match least {
        Least::Any => found >= 1,
        Least::All => found == of,
        Least::Number(n) => found >= n,
        Least::Past => false,
    }
}

/// Whether a condition holds, `depth` parts deep. A test is true or false: "A
/// test therefore never sees a missing value, so `and`, `or` and `not` are
/// two-valued" (profile, "missing").
pub open spec fn holds(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 5nat,
{
    if depth >= DEPTH {
        box_holds(q, part)
    } else {
        match part.is {
            Kind::And(parts) => forall|i: int|
                0 <= i < parts@.len() ==> holds(q, #[trigger] parts@[i], depth + 1),
            Kind::Or(parts) => exists|i: int|
                0 <= i < parts@.len() && holds(q, #[trigger] parts@[i], depth + 1),
            Kind::Not(of) => !holds(q, *of, depth + 1),
            Kind::Of(least, parts) => if parts@.len() > 100 {
                box_holds(q, part)
            } else {
                enough(
                    least,
                    tally(
                        Seq::new(
                            parts@.len(),
                            |i: int| 0 <= i < parts@.len() && holds(q, parts@[i], depth + 1),
                        ),
                    ),
                    parts@.len(),
                )
            },
            Kind::Compare(_, _, _, _) => tested(q, part, depth),
            Kind::In(_, _, _, _) => tested(q, part, depth),
            Kind::Call(_) => tested(q, part, depth),
            Kind::Variable(name) => exists_named(q, name@),
            _ => one(leaf(q, part, depth, None)) == Value::Bool(true),
        }
    }
}

/// A comparison, an `in` or a call as a test. `any` and `all` in it stand for
/// the smallest test that has them: it holds for one element of the list, or for
/// every one. No page says what two of them in one test mean.
pub open spec fn tested(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 4nat,
{
    let found = eaches_of(part);
    if found.len() == 0 {
        atom(q, part, depth, None)
    } else if found.len() == 1 {
        match found[0].is {
            Kind::Each(every, of) => match of.is {
                Kind::Field(path) => {
                    let list = each_list(q, path);
                    if every {
                        forall|i: int|
                            0 <= i < list.len() ==> atom(q, part, depth, Some(#[trigger] list[i]))
                    } else {
                        exists|i: int|
                            0 <= i < list.len() && atom(q, part, depth, Some(#[trigger] list[i]))
                    }
                },
                _ => box_holds(q, part),
            },
            _ => box_holds(q, part),
        }
    } else {
        box_holds(q, part)
    }
}

/// One test, with the element that its `any` or `all` is at.
pub open spec fn atom(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> bool
    decreases part, 3nat,
{
    match part.is {
        Kind::Compare(a, sign, b, nocase) => {
            let of_a = grouped_side(q, *a);
            let of_b = grouped_side(q, *b);
            if (of_a is Some && !is_empty_text(*b)) || (of_b is Some && !is_empty_text(*a)) {
                // A grouped field: some value of some field; `!=` is `not =`.
                let other = if of_a is Some {
                    value_in(q, *b, depth + 1, bound)
                } else {
                    value_in(q, *a, depth + 1, bound)
                };
                let names = if of_a is Some {
                    of_a->0
                } else {
                    of_b->0
                };
                let found = grouped_holds(
                    q,
                    names,
                    other,
                    a.is is Regex || b.is is Regex,
                    nocase || search_ignores(q),
                );
                if sign == Sign::Eq {
                    found
                } else if sign == Sign::Ne {
                    !found
                } else {
                    box_holds(q, part)
                }
            } else if is_boolean(a.is) || is_boolean(b.is) {
                box_holds(q, part)
            } else {
                let x = value_in(q, *a, depth + 1, bound);
                let y = value_in(q, *b, depth + 1, bound);
                let types = (typing(q, *a), typing(q, *b));
                let folded = ignores_case(q, nocase, types.0, types.1);
                if a.is is Regex || b.is is Regex {
                    // "`!=` is `not =`, so it holds where the value is missing."
                    let found = if b.is is Regex {
                        found_in(q, text_of(y), x, folded)
                    } else {
                        found_in(q, text_of(x), y, folded)
                    };
                    if sign == Sign::Eq {
                        found
                    } else if sign == Sign::Ne {
                        !found
                    } else {
                        box_holds(q, part)
                    }
                } else {
                    let left = if b.is is Bound {
                        instant(y, x)
                    } else {
                        x
                    };
                    let right = if a.is is Bound {
                        instant(x, y)
                    } else {
                        y
                    };
                    if sign == Sign::Eq {
                        equal(q, left, right, folded)
                    } else if sign == Sign::Ne {
                        !equal(q, left, right, folded)
                    } else if types.0 is Enum || types.1 is Enum {
                        // The profile's box "enum order".
                        box_holds(q, part)
                    } else {
                        ordered(left, right, sign)
                    }
                }
            }
        },
        Kind::In(a, within, b, nocase) => match grouped_side(q, *a) {
            Some(names) => exists|i: int, j: int|
                0 <= i < names.len() && 0 <= j < grouped_list(q, names[i]).len() && found_among(
                    q,
                    within,
                    #[trigger] grouped_list(q, names[i])[j],
                    b.is,
                    nocase || search_ignores(q),
                ) == Some(true),
            None => if is_boolean(a.is) {
                box_holds(q, part)
            } else {
                let x = one(value_in(q, *a, depth + 1, bound));
                match found_among(
                    q,
                    within,
                    x,
                    b.is,
                    ignores_case(q, nocase, typing(q, *a), Typing::Unknown),
                ) {
                    Some(found) => found,
                    None => box_holds(q, part),
                }
            },
        },
        _ => one(leaf(q, part, depth, bound)) == Value::Bool(true),
    }
}

/// The value of an expression inside another: an aggregate's is the group's, a
/// test's is whether it holds.
pub open spec fn value_in(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 6nat,
{
    if q.totals.dom().contains(part.at) {
        q.totals[part.at]
    } else if is_boolean(part.is) {
        Value::Bool(holds(q, part, depth))
    } else if depth >= DEPTH {
        boxed(q, part)
    } else {
        leaf(q, part, depth, bound)
    }
}

/// What an argument of a call gives. A function of arrays has the whole list of
/// a repeated field; a word, which a metric takes, is its text.
pub open spec fn given(
    q: Asked,
    part: Part,
    call: Call,
    at: int,
    depth: nat,
    bound: Option<Value>,
) -> Value
    decreases part, 0nat,
    when part.is matches Kind::Call(c) && c == call
{
    if 0 <= at < call.args@.len() {
        match call.args@[at].value {
            None => Value::Missing,
            Some(of) => match of.is {
                Kind::Word(_) => match call.args@[at].value_at {
                    Some(place) => Value::Str(source_at(q.query, place)),
                    None => Value::Missing,
                },
                Kind::Field(path) => if "arrays."@.is_prefix_of(call.name@) && is_list(q, path) {
                    Value::List(whole(q, path))
                } else {
                    value_in(q, of, depth + 1, bound)
                },
                _ => value_in(q, of, depth + 1, bound),
            },
        }
    } else {
        Value::Missing
    }
}

/// `[a, b]`. More than 1,000 elements is past a limit of ours.
pub open spec fn listed_parts(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::Array(parts) => if parts@.len() > 1000 {
            boxed(q, part)
        } else {
            Value::List(
                Seq::new(
                    parts@.len(),
                    |i: int|
                        if 0 <= i < parts@.len() {
                            value_in(q, parts@[i], depth + 1, bound)
                        } else {
                            Value::Missing
                        },
                ),
            )
        },
        _ => boxed(q, part),
    }
}

/// A chain of arithmetic.
pub open spec fn chain(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::Math(first, rest) => calculated(
            value_in(q, *first, depth + 1, bound),
            Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        (rest@[i].0, value_in(q, rest@[i].1, depth + 1, bound))
                    } else {
                        (Operator::Add, Value::Missing)
                    },
            ),
        ),
        _ => boxed(q, part),
    }
}

/// `if(a, b)` and `if(a, b, c)`. "You can omit the ELSE_CLAUSE if the data type
/// is integer or a float. If omitted, the ELSE_CLAUSE evaluates to 0" (nested
/// if).
pub open spec fn chosen(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::If(parts) => if 2 <= parts@.len() <= 3 {
            if holds(q, parts@[0], depth + 1) {
                value_in(q, parts@[1], depth + 1, bound)
            } else if parts@.len() == 3 {
                value_in(q, parts@[2], depth + 1, bound)
            } else {
                Value::Int(0)
            }
        } else {
            boxed(q, part)
        },
        _ => boxed(q, part),
    }
}

/// A call. More than 32 arguments is past a limit of ours.
pub open spec fn called(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::Call(call) => if call.args@.len() > 32 {
            boxed(q, part)
        } else {
            call_value(
                q,
                call,
                Seq::new(call.args@.len(), |i: int| given(q, part, call, i, depth, bound)),
                boxed(q, part),
            )
        },
        _ => boxed(q, part),
    }
}

/// An expression that is no test by its kind.
pub open spec fn leaf(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 2nat,
{
    match part.is {
        // "No page says whether the backslash of these is a part of the text"
        // (profile, open `string_escape`): without it, or with it.
        Kind::Text(texts) => if texts@.len() == 1 {
            Value::Str(texts@[0]@)
        } else if texts@.len() == 2 {
            Value::Str(
                if crate::told::second(q.env, "yaral:string_escape"@) {
                    texts@[1]@
                } else {
                    texts@[0]@
                },
            )
        } else {
            boxed(q, part)
        },
        Kind::Regex(pattern) => Value::Str(pattern@),
        Kind::Int(n) => Value::Int(n as int),
        Kind::Real(r) => Value::Real(r.to_bits_spec()),
        // "`timestamp.seconds` is a number of seconds": a duration is one too.
        Kind::Duration(seconds) => Value::Int(seconds as int),
        Kind::Bool(b) => Value::Bool(b),
        Kind::Array(_) => listed_parts(q, part, depth, bound),
        Kind::Field(path) => field_here(q, path, part),
        Kind::Column(table, name) => column_value(q, table@, name@),
        Kind::Variable(name) => held(q, name@),
        Kind::Count(name) => counted(q, name@),
        Kind::Bound(start) => match q.bounds {
            Some((first, last)) => if start {
                first
            } else {
                last
            },
            None => Value::Missing,
        },
        Kind::Each(_, of) => match bound {
            Some(element) => element,
            None => match of.is {
                Kind::Field(path) => Value::List(each_list(q, path)),
                _ => boxed(q, part),
            },
        },
        Kind::Math(_, _) => chain(q, part, depth, bound),
        Kind::Minus(of) => arithmetic(
            Operation::Subtract,
            Value::Int(0),
            value_in(q, *of, depth + 1, bound),
        ),
        Kind::If(_) => chosen(q, part, depth, bound),
        Kind::Call(_) => called(q, part, depth, bound),
        _ => boxed(q, part),
    }
}

/// The value of an expression, `depth` parts deep.
pub open spec fn value(q: Asked, part: Part, depth: nat) -> Value {
    value_in(q, part, depth, None)
}

} // verus!
