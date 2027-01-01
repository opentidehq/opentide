//! Values of KQL: sets of outcomes, the profile's rows, conversions,
//! comparisons, arithmetic and access into a `dynamic`.
#[cfg(verus_keep_ghost)]
use super::super::tree::Sign;
#[cfg(verus_keep_ghost)]
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::texts::letters_only;
#[cfg(verus_keep_ghost)]
use super::{Asked, Tabled, kept_as, loose, number_type, type_named, whole_type};
#[cfg(verus_keep_ghost)]
use crate::fill::{Absent, Given, expression_gives};
#[cfg(verus_keep_ghost)]
use crate::form::{Constant, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
#[cfg(verus_keep_ghost)]
use crate::profile::{EntrySays, LowersSays, RowsSay};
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
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, both};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::constant;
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
use opentide_semantics::text::{digits_at, fold, read_number, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, value_at};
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
            pair(a, b, x, y) && match both(x, y) {
                Err(stop) => t == Err::<Truth, Stop>(stop),
                Ok((x, y)) => make(x, y)(t),
            }
}

/// What `next` makes of the values of two, where both are there. Of two stops
/// the module reports one as `both` does: a stop of the run wins over a
/// dropped row, whichever argument it is of.
pub(in crate::kql) open spec fn bind_both(
    a: Comes,
    b: Comes,
    next: spec_fn(Value, Value) -> Comes,
) -> Comes {
    |r: Fate<Value>|
        exists|x: Fate<Value>, y: Fate<Value>| #[trigger]
            pair(a, b, x, y) && match both(x, y) {
                Err(stop) => r == Err::<Value, Stop>(stop),
                Ok((x, y)) => next(x, y)(r),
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
    pub(in crate::kql) template: Option<formal::Json>,
    /// Whether it is a test.
    pub(in crate::kql) test: bool,
    /// The types its arguments are converted to; the last one stays.
    pub(in crate::kql) takes: Seq<Text>,
    /// The type it gives.
    pub(in crate::kql) gives: Option<Text>,
    /// What it gives without its one argument.
    pub(in crate::kql) absent: Option<Absent>,
}

/// An entry of a profile, as its meaning reads it.
pub(in crate::kql) open spec fn rowed(of: EntrySays) -> Rowed {
    Rowed {
        template: match of.lowers {
            LowersSays::Term(t) | LowersSays::Test(t) => Some(t),
            _ => None,
        },
        test: of.lowers is Test,
        takes: of.takes,
        gives: of.gives,
        absent: if of.lowers is Test {
            None
        } else {
            of.absent
        },
    }
}

/// The row that a profile has for an entry, by what it is of (`function`,
/// `conversion`, `arithmetic`) and its name; none where it has no such row.
pub(in crate::kql) open spec fn row_of(rows: RowsSay, kind: Text, name: Text) -> Option<Rowed> {
    if rows.contains_key((kind, name)) {
        Some(rowed(rows[(kind, name)]))
    } else {
        None
    }
}

/// The name of the row that an entry has for this many arguments.
pub(in crate::kql) open spec fn counted(name: Text, arguments: nat) -> Text {
    name + "::"@ + decimal_text(arguments)
}

/// The row of an entry for this many arguments: that of their number, before
/// the one for any.
pub(in crate::kql) open spec fn row_for(
    rows: RowsSay,
    kind: Text,
    name: Text,
    arguments: nat,
) -> Option<Rowed> {
    match row_of(rows, kind, counted(name, arguments)) {
        Some(row) => Some(row),
        None => row_of(rows, kind, name),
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

/// Whether an argument that is written as a constant is one that a module can
/// hold, and what it comes to is that constant. A row may take the constant out
/// of its term (`{"bare": n}`), so nothing else may be written there.
pub(in crate::kql) open spec fn own_constant(given: Given, may: Comes) -> bool {
    get(given.term.formal(), "const"@) is Some ==> (constant(given.term.formal()) matches Some(v)
        && match given.test {
        Some(_) => v is Missing,
        None => may(Ok(v)),
    })
}

/// Whether these terms, in a world of this environment, are arguments of a row
/// that come to what the query's do, and `j` is the row filled with them.
pub(in crate::kql) open spec fn filled(
    q: Asked,
    template: formal::Json,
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
    &&& forall|i: int| 0 <= i < args.len() ==> own_constant(#[trigger] given[i], args[i])
    &&& expression_gives(template, absent, given, j)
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

/// [`filled`] at a place with the row `r`, whatever the asking's own row is.
pub(in crate::kql) open spec fn filled_at(
    q: Asked,
    r: Record,
    template: formal::Json,
    absent: Option<Absent>,
    args: Seq<Comes>,
    w: World,
    at: Scope,
    given: Seq<Given>,
    j: formal::Json,
) -> bool {
    filled(Asked { row: r, ..q }, template, absent, args, w, at, given, j)
}

/// What the expression of a row gives over any arguments that come to what the
/// query's do. It depends on the arguments alone, so the place that shows an
/// outcome may have any row, not only the one that is asked about (#5243).
pub(in crate::kql) open spec fn expressed(q: Asked, row: Rowed, args: Seq<Comes>) -> Comes {
    |f: Fate<Value>|
        exists|r: Record, w: World, at: Scope, given: Seq<Given>, j: formal::Json| #[trigger]
            filled_at(q, r, row.template->0, row.absent, args, w, at, given, j) && row_outcome(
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

/// The box of a function that gives a string: as it is, or "" where it is
/// null, for a `string` is never null.
pub(in crate::kql) open spec fn text_box(q: Asked, name: Text, args: Seq<Comes>) -> Comes {
    or_no_text(by_box(q, name, args))
}

/// Of a function that gives a string, "" where it gives null: "a `string` is never null".
pub(in crate::kql) open spec fn or_no_text(may: Comes) -> Comes {
    either(
        may,
        mapped(
            may,
            |v: Value|
                if one(v) is Missing {
                    Value::Str(Seq::empty())
                } else {
                    v
                },
        ),
    )
}

/// What an entry of the profile gives: the outcomes of its row's own expression,
/// or of the box of its name. A name without such an expression gives only that
/// box. A function of the entry's that gives a string may give "" for null.
pub(in crate::kql) open spec fn by_row(
    q: Asked,
    kind: Text,
    name: Text,
    args: Seq<Comes>,
) -> Comes {
    match row_for(q.rows, kind, name, args.len()) {
        Some(row) => {
            let made = if row.template is Some {
                either(expressed(q, row, args), by_box(q, name, args))
            } else {
                by_box(q, name, args)
            };
            if kind == "function"@ && row.gives == Some("string"@) {
                or_no_text(made)
            } else {
                made
            }
        },
        None => by_box(q, name, args),
    }
}

// ------------------------------------------------------------------ conversions
/// The outcomes but null.
pub(in crate::kql) open spec fn present(a: Comes) -> Comes {
    |f: Fate<Value>| a(f) && !(f matches Ok(v) && one(v) is Missing)
}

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

/// What KQL reads in this text as a value of this type; none where nobody
/// says.
pub(in crate::kql) uninterp spec fn text_read(to: Type, s: Text) -> Option<Value>;

/// The first moment of the year 1, from which KQL counts a time's ticks.
pub(in crate::kql) open spec fn year_one() -> int {
    -62_135_596_800 * second()
}

/// So many ticks of 100 nanoseconds, as a `timespan`, or as the `datetime`
/// that many after the year 1.
pub(in crate::kql) open spec fn of_ticks(n: int, to: Type) -> Value {
    if to == Type::Time {
        Value::Time(year_one() + 100 * n)
    } else {
        Value::Duration(100 * n)
    }
}

/// A whole number of ticks as a `datetime` or a `timespan`; of anything else
/// null.
pub(in crate::kql) open spec fn ticked(v: Value, to: Type) -> Value {
    match one(v) {
        Value::Int(n) => of_ticks(n, to),
        _ => Value::Missing,
    }
}

/// The text of a `bool`.
pub(in crate::kql) open spec fn bool_text(b: bool) -> Text {
    if b {
        "True"@
    } else {
        "False"@
    }
}

/// What a text that the query writes is, read as a value of a type: a whole
/// number by its digits, a `bool` as `true`, `false` or a number that is not
/// 0, and else what [`text_read`] says.
pub(in crate::kql) open spec fn written_text(to: Type, s: Text) -> Option<Value> {
    if whole_type(to) {
        match read_number(s) {
            Some(Value::Int(n)) => Some(Value::Int(n)),
            _ => text_read(to, s),
        }
    } else if to == Type::Bool {
        if fold(Case::Ascii, s) == "true"@ {
            Some(Value::Bool(true))
        } else if fold(Case::Ascii, s) == "false"@ {
            Some(Value::Bool(false))
        } else {
            match read_number(s) {
                Some(Value::Int(n)) => Some(Value::Bool(n != 0)),
                // As measured, of a number with a fraction or an exponent and
                // of another word null.
                Some(_) => Some(Value::Missing),
                None => if s.len() == 0 || letters_only(Some(Value::Str(s))) {
                    Some(Value::Missing)
                } else {
                    text_read(to, s)
                },
            }
        }
    } else if to == Type::Guid && s.len() < 32 {
        // Too short for a `guid`.
        Some(Value::Missing)
    } else {
        text_read(to, s)
    }
}

/// The digits of a whole number, with its sign.
pub(in crate::kql) open spec fn whole_text(n: int) -> Text {
    if n < 0 {
        "-"@ + decimal_text((-n) as nat)
    } else {
        decimal_text(n as nat)
    }
}

/// The text of a `real` that is a whole number a `long` has, `5.0`; none for
/// any other.
pub(in crate::kql) open spec fn real_text(c: Value) -> Option<Value> {
    match cast(c, Kind::Int, None, Fraction::Cut) {
        Value::Int(n) => if real_of(Value::Int(n)) == c {
            Some(Value::Str(whole_text(n) + ".0"@))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a `real` is no number.
pub(in crate::kql) open spec fn not_a_number(c: Value) -> bool {
    c matches Value::Real(bits) && bits & 0x7ff0_0000_0000_0000u64 == 0x7ff0_0000_0000_0000u64
        && bits & 0x000f_ffff_ffff_ffffu64 != 0
}

/// Whether a type has room for a value: an `int` and a `long` have their
/// ranges.
pub(in crate::kql) open spec fn has_room(to: Type, v: Value) -> bool {
    match v {
        Value::Int(n) => (to == Type::Int ==> -0x8000_0000 <= n <= 0x7fff_ffff) && (to == Type::Long
            ==> -0x8000_0000_0000_0000 <= n <= 0x7fff_ffff_ffff_ffff),
        _ => true,
    }
}

/// What a constant that the query writes is as a value of another type
/// ([`read_value`]), where the type has room for it. Past that only the row or
/// the box says what KQL gives: it wraps round, saturates or gives null.
pub(in crate::kql) open spec fn read_constant(from: Type, to: Type, c: Value) -> Option<Value> {
    match read_value(from, to, c) {
        Some(v) => if has_room(to, v) && !(c is Real && whole_type(to) && v is Missing) {
            Some(v)
        } else {
            None
        },
        None => None,
    }
}

/// What a constant that the query writes is as a value of another type, where
/// that can be said while translating. Null is "" as a string and null as any
/// other type. A text is read ([`written_text`]). A whole number is its
/// digits as a string, a time's ticks, and as a `bool` true when not 0. A
/// `real` as a whole number is cut, as a `bool` true when not 0 and null of
/// none, and as a string `5.0`. A `bool` is "True" or "False", and "true" or
/// "false" where it is a `dynamic`. Of a `dynamic` also the value itself.
pub(in crate::kql) open spec fn read_value(from: Type, to: Type, c: Value) -> Option<Value> {
    let dynamic = from == Type::Dyn;
    match c {
        Value::Missing => if to == Type::Str {
            Some(Value::Str(Seq::empty()))
        } else if !loose(to) {
            Some(Value::Missing)
        } else {
            None
        },
        Value::Str(s) => if (from == Type::Str || dynamic) && to != Type::Str && !loose(to) {
            written_text(to, s)
        } else if dynamic && to == Type::Str {
            Some(c)
        } else {
            None
        },
        Value::Real(_) => if whole_type(to) {
            Some(cast(c, Kind::Int, None, Fraction::Cut))
        } else if to == Type::Bool && (from == Type::Real || dynamic) {
            if not_a_number(c) {
                Some(Value::Missing)
            } else {
                Some(Value::Bool(nonzero(Some(c))))
            }
        } else if to == Type::Str && (from == Type::Real || dynamic) {
            real_text(c)
        } else {
            None
        },
        Value::Int(n) => if !(whole_type(from) || dynamic) {
            None
        } else if to == Type::Time || to == Type::Span {
            Some(of_ticks(n, to))
        } else if to == Type::Str {
            Some(Value::Str(whole_text(n)))
        } else if to == Type::Bool {
            Some(Value::Bool(n != 0))
        } else if dynamic && whole_type(to) {
            Some(c)
        } else if dynamic && to == Type::Real {
            Some(real_of(c))
        } else {
            None
        },
        Value::Bool(b) => if from == Type::Bool && to == Type::Str {
            Some(Value::Str(bool_text(b)))
        } else if dynamic && to == Type::Str {
            Some(
                Value::Str(
                    if b {
                        "true"@
                    } else {
                        "false"@
                    },
                ),
            )
        } else if dynamic && whole_type(to) {
            Some(
                Value::Int(
                    if b {
                        1
                    } else {
                        0
                    },
                ),
            )
        } else if dynamic && to == Type::Bool {
            Some(c)
        } else {
            None
        },
        _ => None,
    }
}

/// A conversion of a constant may also give what the constant reads as
/// ([`read_constant`]); `c` is the constant, where the query writes one.
pub(in crate::kql) open spec fn as_written(
    may: Comes,
    from: Type,
    to: Type,
    c: Option<Value>,
) -> Comes {
    match c {
        Some(v) => match read_constant(from, to, v) {
            Some(w) => either(may, just(w)),
            None => may,
        },
        None => may,
    }
}

/// A value of one type as one of another, by the profile's row of kind
/// `conversion`; a pair without a row is unsaid. An `int` may also go by the
/// `long` row, for it is one, and a `guid` is a `string` of lower-case
/// letters.
pub(in crate::kql) open spec fn converted(q: Asked, v: Comes, from: Type, to: Type) -> Comes {
    let name = type_name(from) + "::"@ + type_name(to);
    if from == to || loose(to) || (from == Type::Int && to == Type::Long) {
        v
    } else if whole_type(from) && to == Type::Real {
        // No row: the number may stay as it is.
        either(v, mapped(v, |x: Value| real_of(x)))
    } else if whole_type(from) && (to == Type::Time || to == Type::Span) {
        // No row: the number counts ticks.
        either(mapped(v, |x: Value| ticked(x, to)), by_box(q, name, seq![v]))
    } else if from == Type::Guid && to == Type::Str {
        // A null `guid` is "", so only a `guid` that is there stays as it is.
        either(present(v), by_row(q, "conversion"@, name, seq![v]))
    } else if from == Type::Real && to == Type::Str {
        // Known difference (#5624): a `decimal` is a `real` here, and KQL
        // writes it without ".0", which only the box of `tostring` can say.
        either(by_row(q, "conversion"@, name, seq![v]), text_box(q, "tostring"@, seq![v]))
    } else {
        let long = type_name(Type::Long) + "::"@ + type_name(to);
        if from == Type::Int && row_for(q.rows, "conversion"@, long, 1) is Some {
            if row_for(q.rows, "conversion"@, name, 1) is Some {
                either(
                    by_row(q, "conversion"@, name, seq![v]),
                    by_row(q, "conversion"@, long, seq![v]),
                )
            } else {
                by_row(q, "conversion"@, long, seq![v])
            }
        } else {
            by_row(q, "conversion"@, name, seq![v])
        }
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

/// Whether an operator asks if two values are equal.
pub(in crate::kql) open spec fn equality(op: Text) -> bool {
    op == "=="@ || op == "!="@ || op == "<>"@
}

/// Whether a value of type `tb` must be converted before it is compared with
/// one of type `ta`: numbers compare as they are, but for a `real` at the right
/// of a whole number.
pub(in crate::kql) open spec fn unlike(ta: Type, tb: Type) -> bool {
    ta != tb && !(number_type(ta) && number_type(tb) && !(whole_type(ta) && tb == Type::Real))
}

/// The type a `dynamic`, a `real` or a text is read as beside a value of this
/// type: beside an `int`, as a `long`. As measured (#5669, comment 8149406306,
/// items 2 and 3), `int(1) < dynamic(3000000000)` is true, and
/// `int(5) == 3000000000.5` and `int(5) == "3000000000"` are false.
pub(in crate::kql) open spec fn met(t: Type) -> Type {
    if t == Type::Int {
        Type::Long
    } else {
        t
    }
}

/// The `int` that the low 32 bits of a whole number are, in two's complement.
pub(in crate::kql) open spec fn low_bits(n: int) -> int {
    let m = n % 0x1_0000_0000;
    if m >= 0x8000_0000 {
        m - 0x1_0000_0000
    } else {
        m
    }
}

/// A whole number by its low 32 bits; anything else as it is.
pub(in crate::kql) open spec fn low_of(v: Value) -> Value {
    match one(v) {
        Value::Int(n) => Value::Int(low_bits(n)),
        w => w,
    }
}

/// The `int` nearest to a `real`, its fraction cut: past an `int`'s range, the
/// end of the range on its side.
pub(in crate::kql) open spec fn nearest_int(v: Value) -> Value {
    match cast(one(v), Kind::Int, None, Fraction::Cut) {
        Value::Int(n) => Value::Int(
            if n < -0x8000_0000 {
                -0x8000_0000
            } else if n > 0x7fff_ffff {
                0x7fff_ffff
            } else {
                n
            },
        ),
        w => w,
    }
}

/// Whether KQL reads the right side of `op` by its low 32 bits: `==` and `!=`
/// with an `int` on the left and a `long` or a value of no fixed type on the
/// right.
pub(in crate::kql) open spec fn by_low_bits(op: Text, ta: Type, tb: Type) -> bool {
    equality(op) && ta == Type::Int && (tb == Type::Long || loose(tb))
}

/// A `real` as the ticks of a `datetime` or a `timespan`, its fraction cut.
pub(in crate::kql) open spec fn real_ticks(v: Value, to: Type) -> Value {
    ticked(cast(one(v), Kind::Int, None, Fraction::Cut), to)
}

/// The ticks of a `datetime`, from the year 1, or of a `timespan`; of anything
/// else null.
pub(in crate::kql) open spec fn ticks_of(v: Value) -> Value {
    match one(v) {
        Value::Time(n) => Value::Int((n - year_one()) / 100),
        Value::Duration(n) => Value::Int(n / 100),
        _ => Value::Missing,
    }
}

/// Two values brought to types that compare; `equal` for `==` and `!=`. "A
/// `dynamic` is converted to the type of what it is compared with"; a `bool`
/// beside a number is a number. For `==` the right side is otherwise read as
/// the left's type: a `real` beside a whole number is cut, one beside a `bool`
/// is true when not 0, and a text is read; beside an `int` all of these are
/// read as a `long` ([`met`]). A whole number or a `real` beside a time counts
/// its ticks, from either side for a whole number; a `real` at the left is
/// compared with the ticks as a `real`, so a fraction equals none. `<` and its
/// like convert nothing else, which KQL refuses (Kusto's analyser 12.4.1: KS106
/// of `t < 5`, `t < 5.0`, `i < "5"`, `s < 5`).
pub(in crate::kql) open spec fn brought(
    q: Asked,
    equal: bool,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
) -> Option<(Comes, Comes)> {
    if loose(ta) && !loose(tb) {
        Some((converted(q, a, ta, met(tb)), b))
    } else if !loose(ta) && loose(tb) {
        Some((a, converted(q, b, tb, met(ta))))
    } else if (loose(ta) && loose(tb)) || ta == tb {
        Some((a, b))
    } else if number_type(ta) && number_type(tb) {
        if equal && whole_type(ta) && tb == Type::Real {
            Some((a, converted(q, b, tb, met(ta))))
        } else {
            Some((a, b))
        }
    } else if equal && ta == Type::Bool && tb == Type::Real {
        Some((a, converted(q, b, tb, ta)))
    } else if ta == Type::Bool && number_type(tb) {
        Some((converted(q, a, Type::Bool, Type::Long), b))
    } else if number_type(ta) && tb == Type::Bool {
        Some((a, converted(q, b, Type::Bool, Type::Long)))
    } else if equal && (ta == Type::Str || tb == Type::Str) {
        Some((a, converted(q, b, tb, met(ta))))
    } else if equal && (ta == Type::Time || ta == Type::Span) && whole_type(tb) {
        Some((a, converted(q, b, tb, ta)))
    } else if equal && whole_type(ta) && (tb == Type::Time || tb == Type::Span) {
        Some((converted(q, a, ta, tb), b))
    } else if equal && (ta == Type::Time || ta == Type::Span) && tb == Type::Real {
        Some((a, mapped(b, |x: Value| real_ticks(x, ta))))
    } else if equal && ta == Type::Real && (tb == Type::Time || tb == Type::Span) {
        Some((a, mapped(b, |x: Value| real_of(ticks_of(x)))))
    } else {
        None
    }
}

/// `a == b`, `a < b` and their like. A column of no known type may also be
/// compared as what it holds, where the other side is no text. Of an equality
/// of two types that are not alike a module may also answer by a box of the
/// operator's name.
///
/// Known difference (#5624): with an `int` on the left KQL's `==` and `!=` read
/// a `long` or a `dynamic` at the right by its low 32 bits ([`by_low_bits`]),
/// so `int(5) == 4294967301` is true, where a module may compare the whole
/// number. Both are meant; `in` beside an `int`, which nobody measured, takes
/// both too.
pub(in crate::kql) open spec fn compared(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
) -> May {
    let holds = |x: Value, y: Value| related(q, op, one(x), one(y));
    let core = match brought(q, equality(op), a, ta, b, tb) {
        Some((x, y)) => both_of(x, y, holds),
        None => anything_said(),
    };
    let natural = (ta == Type::Unknown && tb != Type::Str && tb != Type::Guid) || (tb
        == Type::Unknown && ta != Type::Str && ta != Type::Guid);
    let boxed = equality(op) && !loose(ta) && !loose(tb) && unlike(ta, tb);
    let low = by_low_bits(op, ta, tb);
    if natural || boxed || low {
        |t: Fate<Truth>|
            {
                ||| core(t)
                ||| natural && both_of(a, b, holds)(t)
                ||| boxed && told_truth(by_box(q, op, seq![a, b]))(t)
                ||| low && both_of(
                    a,
                    mapped(converted(q, b, tb, Type::Long), |x: Value| low_of(x)),
                    holds,
                )(t)
            }
    } else {
        core
    }
}

/// [`compared`], where `c` is the right side's constant: for `==` and `!=` it
/// may also be read as the left's type while translating ([`read_constant`]).
///
/// Known difference (#5624): with an `int` on the left KQL reads a `real`
/// constant as the nearest `int` ([`nearest_int`]), where a module may read it
/// by its own value. Both are meant.
pub(in crate::kql) open spec fn compared_to(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    c: Option<Value>,
) -> May {
    let typed = typed_constant(q, op, a, ta, b, tb, c);
    match c {
        Some(Value::Real(bits)) if equality(op) && ta == Type::Int && tb == Type::Real => {
            let near = just(nearest_int(Value::Real(bits)));
            |t: Fate<Truth>| typed(t) || compared(q, op, a, ta, near, Type::Int)(t)
        },
        _ => typed,
    }
}

/// [`compared_to`] but for the nearest `int` of a `real`: for `==` and `!=` the
/// right side's constant may be read while translating as the left's type.
/// Beside a `bool` that reads a number as a `bool`, which Kusto does not
/// ([`compared_sides`]).
pub(in crate::kql) open spec fn typed_constant(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    c: Option<Value>,
) -> May {
    match c {
        Some(v) if equality(op) && !loose(ta) && ta != tb => match read_constant(tb, met(ta), v) {
            Some(w) => |t: Fate<Truth>|
                compared(q, op, a, ta, b, tb)(t) || compared(q, op, a, ta, just(w), met(ta))(t),
            None => compared(q, op, a, ta, b, tb),
        },
        _ => compared(q, op, a, ta, b, tb),
    }
}

/// A constant of one type read as another while translating, as
/// [`read_constant`] reads it, and a `bool` as a whole number 1 or 0, as the
/// rows `bool::long` and `bool::int` say ("true is 1, false 0").
pub(in crate::kql) open spec fn read_side(from: Type, to: Type, c: Value) -> Option<Value> {
    match c {
        Value::Bool(b) if from == Type::Bool && whole_type(to) => Some(
            Value::Int(
                if b {
                    1
                } else {
                    0
                },
            ),
        ),
        _ => read_constant(from, to, c),
    }
}

/// [`typed_constant`] for `<` and its like: the right side's constant may be
/// read while translating where [`brought`] converts that side, a loose one
/// as the left's type and a `bool` beside a number as a `long`.
pub(in crate::kql) open spec fn ordered_constant(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    c: Option<Value>,
) -> May {
    let to = if loose(tb) {
        met(ta)
    } else {
        Type::Long
    };
    match c {
        Some(v) if (!loose(ta) && loose(tb)) || (number_type(ta) && tb
            == Type::Bool) => match read_side(tb, to, v) {
            Some(w) => |t: Fate<Truth>|
                compared(q, op, a, ta, b, tb)(t) || compared(q, op, a, ta, just(w), to)(t),
            None => compared(q, op, a, ta, b, tb),
        },
        _ => compared(q, op, a, ta, b, tb),
    }
}

/// The type [`brought`] converts the right side to, where it converts that
/// side by a conversion; `equal` for `==` and `!=`. [`compared_sides`] reads
/// the right constant as this type (`checks::lemma_right_reading`).
pub(in crate::kql) open spec fn right_as(equal: bool, ta: Type, tb: Type) -> Option<Type> {
    if loose(ta) {
        None
    } else if loose(tb) {
        Some(met(ta))
    } else if ta == tb {
        None
    } else if number_type(ta) && number_type(tb) {
        if equal && whole_type(ta) && tb == Type::Real {
            Some(met(ta))
        } else {
            None
        }
    } else if equal && ta == Type::Bool && tb == Type::Real {
        Some(ta)
    } else if ta == Type::Bool && number_type(tb) {
        None
    } else if number_type(ta) && tb == Type::Bool {
        Some(Type::Long)
    } else if equal && (ta == Type::Str || tb == Type::Str) {
        Some(met(ta))
    } else if equal && (ta == Type::Time || ta == Type::Span) && whole_type(tb) {
        Some(ta)
    } else {
        None
    }
}

/// The type [`brought`] converts the left side to, where it converts that
/// side by a conversion; `equal` for `==` and `!=`.
pub(in crate::kql) open spec fn left_as(equal: bool, ta: Type, tb: Type) -> Option<Type> {
    if loose(ta) && !loose(tb) {
        Some(met(tb))
    } else if loose(ta) || loose(tb) || ta == tb || (number_type(ta) && number_type(tb)) || (equal
        && ta == Type::Bool && tb == Type::Real) {
        None
    } else if ta == Type::Bool && number_type(tb) {
        Some(Type::Long)
    } else if number_type(ta) && tb == Type::Bool {
        None
    } else if equal && (ta == Type::Str || tb == Type::Str) {
        None
    } else if equal && (ta == Type::Time || ta == Type::Span) && whole_type(tb) {
        None
    } else if equal && whole_type(ta) && (tb == Type::Time || tb == Type::Span) {
        Some(tb)
    } else {
        None
    }
}

/// `a == b`, `a < b` and their like, where `ca` is the left side's constant
/// and `cb` the right's. Each constant may be read while translating as the
/// type [`brought`] converts its side to: the right one as [`compared_to`]
/// reads it for `==` and as [`ordered_constant`] for `<` and its like, the left
/// one where `brought` converts the left side ([`left_as`]), as
/// `dynamic("5") == 5` and `true < 5` are. As measured, a `bool` beside a
/// number is the number it is (`true == 2` and, of a column, `b == 2` are
/// false), so there the number is not read as a `bool`, which
/// [`compared_to`] does.
pub(in crate::kql) open spec fn compared_sides(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    ca: Option<Value>,
    b: Comes,
    tb: Type,
    cb: Option<Value>,
) -> May {
    let right = if !equality(op) {
        ordered_constant(q, op, a, ta, b, tb, cb)
    } else if ta == Type::Bool && whole_type(tb) {
        // As measured, the number is not read as a `bool`.
        compared(q, op, a, ta, b, tb)
    } else {
        compared_to(q, op, a, ta, b, tb, cb)
    };
    match (ca, left_as(equality(op), ta, tb)) {
        (Some(v), Some(to)) => match read_side(ta, to, v) {
            Some(w) => |t: Fate<Truth>| right(t) || compared(q, op, just(w), to, b, tb)(t),
            None => right,
        },
        _ => right,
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

/// A sign as KQL writes it, which names the box of it.
pub(in crate::kql) open spec fn sign_name(sign: Sign) -> Text {
    match sign {
        Sign::Plus => "+"@,
        Sign::Minus => "-"@,
        Sign::Times => "*"@,
        Sign::Over => "/"@,
        Sign::Modulo => "%"@,
    }
}

/// The nanoseconds that a `dynamic` counts beside a time: a number is ticks of
/// 100 nanoseconds, cut, a `bool` one tick or none, a `timespan` itself and a
/// `datetime` the time since the year 1. A text counts only beside a
/// `timespan` (`texts`), as the span that it reads as.
pub(in crate::kql) open spec fn ticks_in(v: Value, texts: bool) -> Option<int> {
    match v {
        Value::Int(n) => Some(100 * n),
        Value::Real(_) => match cast(v, Kind::Int, None, Fraction::Cut) {
            Value::Int(n) => Some(100 * n),
            _ => None,
        },
        Value::Bool(b) => Some(
            if b {
                100
            } else {
                0
            },
        ),
        Value::Duration(n) => Some(n),
        Value::Time(n) => Some(n - year_one()),
        Value::Str(s) => if texts {
            match text_read(Type::Span, s) {
                Some(Value::Duration(n)) => Some(n),
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// `d + t` or `d - t` of a `dynamic` `d` and a `datetime` or a `timespan` `t`,
/// `typed` being `t`'s type; `first` when `d` stands at the left. Beside a
/// `datetime` `d` counts as a `timespan` for `+` and as a `datetime` for `-`.
/// Where it counts as neither, or a side is null, the result is null.
pub(in crate::kql) open spec fn timed_value(
    sign: Sign,
    typed: Type,
    d: Value,
    t: Value,
    first: bool,
) -> Value {
    match (ticks_in(d, typed == Type::Span), one(t)) {
        (Some(x), Value::Time(at)) if typed == Type::Time => if sign == Sign::Plus {
            Value::Time(at + x)
        } else if first {
            Value::Duration(year_one() + x - at)
        } else {
            Value::Duration(at - (year_one() + x))
        },
        (Some(x), Value::Duration(y)) if typed == Type::Span => if sign == Sign::Plus {
            Value::Duration(x + y)
        } else if first {
            Value::Duration(x - y)
        } else {
            Value::Duration(y - x)
        },
        _ => Value::Missing,
    }
}

/// The same of what the two sides come to.
pub(in crate::kql) open spec fn timed(
    sign: Sign,
    typed: Type,
    a: Comes,
    b: Comes,
    first: bool,
) -> Comes {
    bind(
        a,
        |x: Value|
            mapped(
                b,
                |y: Value|
                    if first {
                        timed_value(sign, typed, x, y, true)
                    } else {
                        timed_value(sign, typed, y, x, false)
                    },
            ),
    )
}

/// Whether arithmetic reads a `bool` of one side as a number.
pub(in crate::kql) open spec fn bool_counts(a: Type, b: Type) -> bool {
    a == Type::Bool && (number_type(b) || b == Type::Bool || b == Type::Span)
}

/// The arithmetic of two values by the profile's row, a loose side converted
/// to the other's type and a `bool` beside a number to a number.
pub(in crate::kql) open spec fn by_types(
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
    } else if bool_counts(ta, tb) {
        (converted(q, a, Type::Bool, Type::Long), Type::Long)
    } else {
        (a, ta)
    };
    let (y, ty) = if loose(tb) && !loose(ta) {
        (converted(q, b, tb, ta), ta)
    } else if bool_counts(tb, ta) {
        (converted(q, b, Type::Bool, Type::Long), Type::Long)
    } else {
        (b, tb)
    };
    by_row(q, "arithmetic"@, arithmetic_row(sign, tx, ty, nonzero(divisor)), seq![x, y])
}

/// `a + b` and its like.
///
/// - A loose side is converted to the other's type.
/// - `+` and `-` of a loose value and a time are what [`timed_value`] says, or
///   a box of the sign's name.
/// - A `bool` beside a number is a number, also by such a box.
/// - A column of no known type may also be taken as what it holds.
pub(in crate::kql) open spec fn sum(
    q: Asked,
    sign: Sign,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    divisor: Option<Value>,
) -> Comes {
    let core = by_types(q, sign, a, ta, b, tb, divisor);
    let boxed = by_box(q, sign_name(sign), seq![a, b]);
    let natural = if ta == Type::Unknown || tb == Type::Unknown {
        either(
            core,
            by_row(q, "arithmetic"@, arithmetic_row(sign, ta, tb, nonzero(divisor)), seq![a, b]),
        )
    } else {
        core
    };
    let adds = sign == Sign::Plus || sign == Sign::Minus;
    let first = loose(ta) && (tb == Type::Time || tb == Type::Span);
    let second_is = loose(tb) && (ta == Type::Time || ta == Type::Span);
    if adds && (first || second_is) {
        let typed = if first {
            tb
        } else {
            ta
        };
        let kusto = either(timed(sign, typed, a, b, first), boxed);
        if typed == Type::Time && sign == Sign::Plus {
            // What `by_types` gives, a time and a time, is not KQL's.
            if ta == Type::Unknown || tb == Type::Unknown {
                either(
                    kusto,
                    by_row(
                        q,
                        "arithmetic"@,
                        arithmetic_row(sign, ta, tb, nonzero(divisor)),
                        seq![a, b],
                    ),
                )
            } else {
                kusto
            }
        } else {
            either(natural, kusto)
        }
    } else if bool_counts(ta, tb) || bool_counts(tb, ta) {
        either(core, boxed)
    } else {
        natural
    }
}

/// `-a` of a number or a span.
///
/// Known difference (#5624): the smallest `long` is missing here, where KQL's
/// wraps round to itself, as measured.
pub(in crate::kql) open spec fn negated(a: Comes, ty: Type) -> Comes {
    if number_type(ty) || ty == Type::Span {
        mapped(a, |v: Value| arithmetic(Operation::Multiply, one(v), Value::Int(-1)))
    } else {
        anything()
    }
}

// ------------------------------------------------------------------ JSON as KQL reads it
/// Whether a text starts as a date does, `2024-01-02`, with nothing or a time
/// after it.
pub(in crate::kql) open spec fn dated(s: Text) -> bool {
    &&& s.len() >= 10
    &&& digits_at(s, 0, 4)
    &&& s[4] == '-'
    &&& digits_at(s, 5, 2)
    &&& s[7] == '-'
    &&& digits_at(s, 8, 2)
    &&& s.len() == 10 || s[10] == ' ' || s[10] == 'T' || s[10] == 't'
}

/// Whether a character is a hexadecimal digit.
pub(in crate::kql) open spec fn hex(c: char) -> bool {
    ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
}

/// Whether a text is a `guid` with its dashes.
pub(in crate::kql) open spec fn guid_like(s: Text) -> bool {
    s.len() == 36 && forall|i: int|
        0 <= i < 36 ==> if i == 8 || i == 13 || i == 18 || i == 23 {
            #[trigger] s[i] == '-'
        } else {
            hex(s[i])
        }
}

/// What KQL's reader of JSON makes of a string: a `guid` in small letters, a
/// date as a `datetime`, any other text as it is.
pub(in crate::kql) open spec fn revived_text(s: Text) -> Value {
    if guid_like(s) {
        Value::Str(fold(Case::Ascii, s))
    } else if dated(s) {
        match text_read(Type::Time, s) {
            Some(w) => w,
            None => Value::Str(s),
        }
    } else {
        Value::Str(s)
    }
}

/// A value that was read from JSON, with [`revived_text`] of each string in it.
pub(in crate::kql) open spec fn revived(v: Value) -> Value
    decreases v, 1nat, 0nat,
{
    match v {
        Value::Str(s) => revived_text(s),
        Value::List(items) => Value::List(revived_items(items, items.len())),
        Value::Map(r) => Value::Map(revived_members(r, r.len())),
        _ => v,
    }
}

/// The same of the first `n` elements.
pub(in crate::kql) open spec fn revived_items(items: Seq<Value>, n: nat) -> Seq<Value>
    decreases items, 0nat, n,
{
    if 0 < n <= items.len() {
        revived_items(items, (n - 1) as nat).push(revived(items[n - 1]))
    } else {
        Seq::empty()
    }
}

/// The same of the first `n` members of a bag.
pub(in crate::kql) open spec fn revived_members(
    r: opentide_semantics::value::Record,
    n: nat,
) -> opentide_semantics::value::Record
    decreases r, 0nat, n,
{
    if 0 < n <= r.len() {
        revived_members(r, (n - 1) as nat).push((r[n - 1].0, revived(r[n - 1].1)))
    } else {
        Seq::empty()
    }
}

/// What was read from JSON as KQL has it, or with its strings left as they are.
///
/// Known difference (#5624): a text in JSON that looks like a time or a `guid`
/// may stay the text it is.
pub(in crate::kql) open spec fn either_revived(may: Comes) -> Comes {
    either(may, mapped(may, |v: Value| revived(v)))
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
                            // `true` is 1 and `false` 0.
                            Value::Bool(b) => mapped(
                                readings(just(v), ty, written, true),
                                |u: Value|
                                    element(
                                        u,
                                        if b {
                                            1
                                        } else {
                                            0
                                        },
                                    ),
                            ),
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
