//! Values of KQL: sets of outcomes, the profile's rows, conversions,
//! comparisons, arithmetic and access into a `dynamic`.
#[cfg(verus_keep_ghost)]
use super::super::tree::Sign;
#[cfg(verus_keep_ghost)]
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::{Asked, Tabled, kept_as, loose, number_type, type_named, whole_type};
#[cfg(verus_keep_ghost)]
use crate::fill::{Absent, Given, Template, row_gives};
#[cfg(verus_keep_ghost)]
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::unknown_box;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, as_value, just, of_each, told_truth, told_value, worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::{plain, value_in};
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::value_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, cast};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction, Kind};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ outcomes
/// Every outcome a box may have: any value, or a stop. This is the meaning of
/// what nothing here says.
pub(in crate::kql) open spec fn anything() -> Comes {
    |f: Fate<Value>| true
}

/// The same of a test.
pub(in crate::kql) open spec fn anything_said() -> May {
    |f: Fate<Truth>| true
}

/// The outcomes of either of two.
pub(in crate::kql) open spec fn either(a: Comes, b: Comes) -> Comes {
    |f: Fate<Value>| a(f) || b(f)
}

/// What `next` makes of each outcome of `first`; a stop stays.
pub(in crate::kql) open spec fn bind(first: Comes, next: spec_fn(Value) -> Comes) -> Comes {
    |r: Fate<Value>|
        exists|f: Fate<Value>| #[trigger]
            first(f) && match f {
                Ok(v) => next(v)(r),
                Err(stop) => r == Err::<Value, Stop>(stop),
            }
}

/// A function of one value.
pub(in crate::kql) open spec fn mapped(a: Comes, make: spec_fn(Value) -> Value) -> Comes {
    bind(a, |v: Value| just(make(v)))
}

/// A function of some values, of which the first stop stops it.
pub(in crate::kql) open spec fn of_all(
    args: Seq<Comes>,
    make: spec_fn(Seq<Value>) -> Value,
) -> Comes {
    of_each(args, |values: Seq<Value>| Ok::<Value, Stop>(make(values)))
}

/// Whether two outcomes are ones that two values may have.
pub(in crate::kql) open spec fn pair(a: Comes, b: Comes, x: Fate<Value>, y: Fate<Value>) -> bool {
    a(x) && b(y)
}

/// A test of two values, of which the first stop stops it.
pub(in crate::kql) open spec fn both_of(
    a: Comes,
    b: Comes,
    make: spec_fn(Value, Value) -> May,
) -> May {
    |t: Fate<Truth>|
        exists|x: Fate<Value>, y: Fate<Value>| #[trigger]
            pair(a, b, x, y) && match x {
                Err(stop) => t == Err::<Truth, Stop>(stop),
                Ok(x) => match y {
                    Err(stop) => t == Err::<Truth, Stop>(stop),
                    Ok(y) => make(x, y)(t),
                },
            }
}

/// A test of one value.
pub(in crate::kql) open spec fn test_of(a: Comes, make: spec_fn(Value) -> May) -> May {
    |t: Fate<Truth>|
        exists|x: Fate<Value>| #[trigger]
            a(x) && match x {
                Err(stop) => t == Err::<Truth, Stop>(stop),
                Ok(x) => make(x)(t),
            }
}

/// The value a literal writes: none for an address, which KQL has no literal of.
pub(in crate::kql) open spec fn written(c: Constant) -> Option<Value> {
    match c {
        crate::form::Constant::Json(j) => Some(value_of(opentide_mir::json(j))),
        _ => value_in(c),
    }
}

// ------------------------------------------------------------------ a list of one
/// **A list of one is its element.** A module reads a column by `one`
/// (`Term::Field`) and has no way back: it cannot tell `[v]` from `v`. So of a
/// loose value that the query does not write, what KQL answers and what a
/// module can answer may differ, and both are meant. This is the one place that
/// says what such a value `v` may be read as:
///
/// - as it stands, which is KQL's own reading;
/// - as its element, where it is a list of one (`tostring(["x"])` is `x`,
///   `d.b` of `[{"b":1}]` is 1);
/// - where it is read as a list (an element by its number, a slice), as the
///   list of it too, where it is no list and not null (`d[0]` of a bag is the
///   bag).
///
/// A value of a type that is not loose, and one that the query writes, is read
/// as it stands and no other way. A function that a row of the profile says
/// reads what it is given as a module does, so it needs nothing from here but
/// what its arguments come to.
pub(in crate::kql) open spec fn reading(v: Value, as_list: bool, u: Value) -> bool {
    ||| u == v
    ||| u == one(v)
    ||| as_list && !(one(v) is List) && !(one(v) is Missing) && u == Value::List(seq![one(v)])
}

/// The outcomes of a value of type `ty` as [`reading`] reads each; `written`
/// when the query writes it.
pub(in crate::kql) open spec fn readings(
    may: Comes,
    ty: Type,
    written: bool,
    as_list: bool,
) -> Comes {
    if !loose(ty) || written {
        may
    } else {
        |f: Fate<Value>|
            exists|g: Fate<Value>| #[trigger]
                may(g) && match g {
                    Ok(v) => f matches Ok(u) && reading(v, as_list, u),
                    Err(stop) => f == Err::<Value, Stop>(stop),
                }
    }
}

/// What a value that a column holds comes to.
pub(in crate::kql) open spec fn held_as(held: Value, ty: Type) -> Comes {
    readings(
        just(
            if loose(ty) {
                held
            } else {
                one(held)
            },
        ),
        ty,
        false,
        false,
    )
}

// ------------------------------------------------------------------ rows
/// A row of the profile, as far as its meaning reads it.
pub(in crate::kql) ghost struct Rowed {
    /// Its expression, with holes; none for a row that says no more than a name
    /// for a box.
    pub(in crate::kql) template: Option<Template>,
    /// Whether it is a test.
    pub(in crate::kql) test: bool,
    /// The types its arguments are converted to; the last one stays.
    pub(in crate::kql) takes: Seq<Text>,
    /// The type it gives.
    pub(in crate::kql) gives: Option<Text>,
    /// What it gives without its one argument.
    pub(in crate::kql) absent: Option<Absent>,
}

/// Stands for the row that KQL's profile (`data/catalogs/kql/mir/*.toml`) has
/// for an entry, by what it is of (`function`, `conversion`, `arithmetic`) and
/// its name, or none where the profile has no row. It says nothing of any row:
/// they are vendor data, held by the tests that read the profile. A proof takes
/// from it only that the lowering fills the row this names (`rows::looked_up`).
pub(in crate::kql) uninterp spec fn row_of(kind: Text, name: Text) -> Option<Rowed>;

/// The name of the row that an entry has for this many arguments.
pub(in crate::kql) open spec fn counted(name: Text, arguments: nat) -> Text {
    name + "::"@ + decimal_text(arguments)
}

/// The row of an entry for this many arguments: that of their number, before
/// the one for any.
pub(in crate::kql) open spec fn row_for(kind: Text, name: Text, arguments: nat) -> Option<Rowed> {
    match row_of(kind, counted(name, arguments)) {
        Some(row) => Some(row),
        None => row_of(kind, name),
    }
}

/// Whether a term of a module in this world, at this place, is asked what the
/// query is.
pub(in crate::kql) open spec fn asks(q: Asked, w: World, at: Scope) -> bool {
    &&& w.env == q.env
    &&& w.module.tokenizers == q.own
    &&& w.run.now == q.now
    &&& at == (Scope {
        row: q.row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: at.site,
    })
}

/// Whether an argument of a row comes to this: as a term, or, where the row
/// asks for a test, as that.
pub(in crate::kql) open spec fn given_as(w: World, at: Scope, given: Given, may: Comes) -> bool {
    match given.test {
        Some(p) => may_be(w, p, at, told_truth(may)) && worth_any(
            w,
            given.term,
            at,
            just(Value::Missing),
        ),
        None => worth_any(w, given.term, at, may),
    }
}

/// Whether these terms, in a world of this environment, are arguments of a row
/// that come to what the query's do, and `j` is the row filled with them.
pub(in crate::kql) open spec fn filled(
    q: Asked,
    template: Template,
    absent: Option<Absent>,
    args: Seq<Comes>,
    w: World,
    at: Scope,
    given: Seq<Given>,
    j: formal::Json,
) -> bool {
    &&& asks(q, w, at)
    &&& given.len() == args.len()
    &&& forall|i: int| 0 <= i < args.len() ==> given_as(w, at, #[trigger] given[i], args[i])
    &&& row_gives(template, absent, given, j)
}

/// Whether the filled row, as a term or a predicate, may give this.
pub(in crate::kql) open spec fn row_outcome(
    test: bool,
    w: World,
    at: Scope,
    j: formal::Json,
    f: Fate<Value>,
) -> bool {
    if test {
        exists|p: opentide_semantics::module::Predicate| #[trigger]
            says(j, p) && f == as_value(pred(w, p, at))
    } else {
        exists|x: opentide_semantics::module::Term| #[trigger]
            says_term(j, x) && f == term(w, x, at)
    }
}

/// What the expression of a row gives over any arguments that come to what the
/// query's do.
pub(in crate::kql) open spec fn expressed(q: Asked, row: Rowed, args: Seq<Comes>) -> Comes {
    |f: Fate<Value>|
        exists|w: World, at: Scope, given: Seq<Given>, j: formal::Json| #[trigger]
            filled(q, row.template->0, row.absent, args, w, at, given, j) && row_outcome(
                row.test,
                w,
                at,
                j,
                f,
            )
}

/// An argument of a box: what it comes to, or that read as a truth value.
pub(in crate::kql) open spec fn passed_on(may: Comes, as_: Comes) -> bool {
    as_ == may || as_ == told_value(told_truth(may))
}

/// What a box of this name gives, which is asked of the arguments: whatever the
/// environment answers for it. A module has one where nobody here says what the
/// call gives, or where it has no room for what the row says. It is visible in
/// the module and is never taken for an answer of KQL's.
pub(in crate::kql) open spec fn by_box(q: Asked, name: Text, args: Seq<Comes>) -> Comes {
    |f: Fate<Value>|
        exists|terms: Seq<Comes>| #[trigger]
            unknown_box(q.env, name, terms)(f) && terms.len() == args.len() && forall|i: int|
                0 <= i < args.len() ==> passed_on(args[i], #[trigger] terms[i])
}

/// What an entry of the profile gives: the outcomes of its row's own expression,
/// or of the box that stands for it. A name without such an expression is
/// unsaid.
pub(in crate::kql) open spec fn by_row(
    q: Asked,
    kind: Text,
    name: Text,
    args: Seq<Comes>,
) -> Comes {
    match row_for(kind, name, args.len()) {
        Some(row) if row.template is Some => either(expressed(q, row, args), by_box(q, name, args)),
        _ => anything(),
    }
}

// ------------------------------------------------------------------ conversions
/// The name of a type in the rows that convert values: a column of no known
/// type is converted as a `dynamic`.
pub(in crate::kql) open spec fn type_name(t: Type) -> Text {
    match t {
        Type::Str => "string"@,
        Type::Int => "int"@,
        Type::Long => "long"@,
        Type::Real => "real"@,
        Type::Bool => "bool"@,
        Type::Time => "datetime"@,
        Type::Span => "timespan"@,
        Type::Guid => "guid"@,
        Type::Dyn | Type::Unknown => "dynamic"@,
    }
}

/// A whole number as a `real`.
pub(in crate::kql) open spec fn real_of(v: Value) -> Value {
    cast(v, Kind::Real, None, Fraction::Cut)
}

/// A value of one type as one of another, by the profile's row of kind
/// `conversion`; a pair without a row is unsaid.
pub(in crate::kql) open spec fn converted(q: Asked, v: Comes, from: Type, to: Type) -> Comes {
    if from == to || loose(to) || (from == Type::Int && to == Type::Long) {
        v
    } else if whole_type(from) && to == Type::Real {
        // No row: the number may stay as it is.
        either(v, mapped(v, |x: Value| real_of(x)))
    } else {
        let name = type_name(from) + "::"@ + type_name(to);
        by_row(q, "conversion"@, name, seq![v])
    }
}

// ------------------------------------------------------------------ comparisons
/// The operator of an order.
pub(in crate::kql) open spec fn order_op(op: Text) -> Option<Op> {
    if op == "<"@ {
        Some(Op::Lt)
    } else if op == "<="@ {
        Some(Op::Le)
    } else if op == ">"@ {
        Some(Op::Gt)
    } else if op == ">="@ {
        Some(Op::Ge)
    } else {
        None
    }
}

/// A comparison of two values of types that compare. "`null == 1` is false,
/// `null != 1` true, `null == null` and every order with a null neither."
pub(in crate::kql) open spec fn related(q: Asked, op: Text, a: Value, b: Value) -> May {
    if op == "=="@ || op == "!="@ || op == "<>"@ {
        if a is Missing && b is Missing {
            only(Truth::Unknown)
        } else {
            let equal = if a is Missing || b is Missing {
                Truth::False
            } else {
                compare(q.env, q.own, plain(Op::Eq, Case::Exact), a, b)
            };
            only(
                if op == "=="@ {
                    equal
                } else {
                    not(equal)
                },
            )
        }
    } else {
        match order_op(op) {
            Some(order) => only(compare(q.env, q.own, plain(order, Case::Exact), a, b)),
            None => anything_said(),
        }
    }
}

/// Two values brought to types that compare. "A `dynamic` is converted to the
/// type of what it is compared with"; a `bool` beside a number is a number.
pub(in crate::kql) open spec fn brought(q: Asked, a: Comes, ta: Type, b: Comes, tb: Type) -> Option<
    (Comes, Comes),
> {
    if loose(ta) && !loose(tb) {
        Some((converted(q, a, ta, tb), b))
    } else if !loose(ta) && loose(tb) {
        Some((a, converted(q, b, tb, ta)))
    } else if (loose(ta) && loose(tb)) || ta == tb || (number_type(ta) && number_type(tb)) {
        Some((a, b))
    } else if ta == Type::Bool && number_type(tb) {
        Some((converted(q, a, Type::Bool, Type::Long), b))
    } else if number_type(ta) && tb == Type::Bool {
        Some((a, converted(q, b, Type::Bool, Type::Long)))
    } else if ta == Type::Str && tb == Type::Guid {
        Some((converted(q, a, Type::Str, Type::Guid), b))
    } else if ta == Type::Guid && tb == Type::Str {
        Some((a, converted(q, b, Type::Str, Type::Guid)))
    } else {
        None
    }
}

/// `a == b`, `a < b` and their like.
pub(in crate::kql) open spec fn compared(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
) -> May {
    match brought(q, a, ta, b, tb) {
        Some((a, b)) => both_of(a, b, |x: Value, y: Value| related(q, op, one(x), one(y))),
        None => anything_said(),
    }
}

// ------------------------------------------------------------------ arithmetic
/// The row of kind `arithmetic` for a sign and two types; `nonzero` when the
/// divisor is a constant other than 0.
pub(in crate::kql) open spec fn arithmetic_row(
    sign: Sign,
    a: Type,
    b: Type,
    nonzero: bool,
) -> Text {
    match sign {
        Sign::Plus => "add"@,
        Sign::Minus => "subtract"@,
        Sign::Times => "multiply"@,
        Sign::Modulo => "modulo"@,
        Sign::Over => if loose(a) || loose(b) {
            "divide::unknown"@
        } else if a == Type::Span && b != Type::Span {
            "divide::timespan"@
        } else if whole_type(a) && whole_type(b) {
            "divide::long"@
        } else if nonzero {
            "divide::real::constant"@
        } else {
            "divide::real"@
        },
    }
}

/// Whether a constant is a number other than 0.
pub(in crate::kql) open spec fn nonzero(c: Option<Value>) -> bool {
    match c {
        Some(Value::Int(n)) => n != 0,
        Some(Value::Duration(n)) => n != 0,
        Some(Value::Real(bits)) => opentide_semantics::number::fraction(Value::Real(bits)).0 != 0,
        _ => false,
    }
}

/// `a + b` and its like, by the types: a loose side is converted to the
/// other's type.
pub(in crate::kql) open spec fn sum(
    q: Asked,
    sign: Sign,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    divisor: Option<Value>,
) -> Comes {
    let (x, tx) = if loose(ta) && !loose(tb) {
        (converted(q, a, ta, tb), tb)
    } else {
        (a, ta)
    };
    let (y, ty) = if loose(tb) && !loose(ta) {
        (converted(q, b, tb, ta), ta)
    } else {
        (b, tb)
    };
    by_row(q, "arithmetic"@, arithmetic_row(sign, tx, ty, nonzero(divisor)), seq![x, y])
}

/// `-a` of a number or a span.
pub(in crate::kql) open spec fn negated(a: Comes, ty: Type) -> Comes {
    if number_type(ty) || ty == Type::Span {
        mapped(a, |v: Value| arithmetic(Operation::Multiply, one(v), Value::Int(-1)))
    } else {
        anything()
    }
}

// ------------------------------------------------------------------ access
/// What a property bag has under a name. As measured, a value that is no bag
/// has nothing, an array of bags too.
pub(in crate::kql) open spec fn property(v: Value, name: Text) -> Value {
    match v {
        Value::Map(r) => value_at(r, name),
        _ => Value::Missing,
    }
}

/// The element of an array at a place from 0, from the end when negative. As
/// measured, past either end there is none, and a bag or a scalar has none.
pub(in crate::kql) open spec fn element(v: Value, at: int) -> Value {
    match v {
        Value::List(items) => {
            let at = if at < 0 {
                at + items.len()
            } else {
                at
            };
            if 0 <= at < items.len() {
                items[at]
            } else {
                Value::Missing
            }
        },
        _ => Value::Missing,
    }
}

/// `a.name`.
pub(in crate::kql) open spec fn member(a: Comes, ty: Type, written: bool, name: Text) -> Comes {
    if loose(ty) {
        mapped(readings(a, ty, written, false), |v: Value| property(v, name))
    } else {
        anything()
    }
}

/// `a[at]`: a bag by a name, an array by a number. As measured, a name is a key
/// also when it is a number's digits, and a `bool` is a number.
pub(in crate::kql) open spec fn indexed(a: Comes, ty: Type, written: bool, at: Comes) -> Comes {
    if loose(ty) {
        bind(
            a,
            |v: Value|
                bind(
                    at,
                    |k: Value|
                        match one(k) {
                            Value::Str(name) => member(just(v), ty, written, name),
                            Value::Int(n) => mapped(
                                readings(just(v), ty, written, true),
                                |u: Value| element(u, n),
                            ),
                            // Kusto reads `true` as 1; no module has to.
                            Value::Bool(_) => anything(),
                            _ => just(Value::Missing),
                        },
                ),
        )
    } else {
        anything()
    }
}

// ------------------------------------------------------------------ toscalar
/// "`toscalar`": the first column of the first row, and of a string without
/// rows "".
pub(in crate::kql) open spec fn scalar_of(t: Tabled) -> Comes {
    if t.columns.len() == 0 {
        anything()
    } else {
        |f: Fate<Value>|
            exists|rows: Fate<Seq<opentide_semantics::value::Record>>| #[trigger]
                (t.may)(rows) && match rows {
                    Err(stop) => f == Err::<Value, Stop>(stop),
                    Ok(rows) => if rows.len() > 0 {
                        held_as(
                            column(Value::Map(rows[0]), kept_as(t.stored, t.columns[0].0)),
                            t.columns[0].1,
                        )(f)
                    } else {
                        f == Ok::<Value, Stop>(
                            if t.columns[0].1 == Type::Str {
                                Value::Str(Seq::empty())
                            } else {
                                Value::Missing
                            },
                        )
                    },
                }
    }
}

} // verus!
