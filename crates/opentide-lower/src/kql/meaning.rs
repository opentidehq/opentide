//! What an expression of KQL means, apart from its lowering: the profile's
//! answers (`data/catalogs/kql/mir/profile.toml`), the measured cases
//! (`tests/cases/kql.json`) and Microsoft's pages as definitions.
//!
//! A value comes to some outcomes, and a test to some truth values. More than
//! one is allowed where a vendor's text leaves it open, and every one where only
//! a box can say. Nothing here speaks of a module's shape; the lowering is
//! proved to give only what is allowed here.
//!
//! This file walks the tree. [`values`] has conversions, comparisons and rows,
//! [`texts`] the operators on texts, [`calls`] the functions, [`times`] the
//! calendar, [`tables`] what a pipeline gives (`toscalar`, `in (T)`, a `let`
//! of rows and a table parameter read it, in one recursion with this file),
//! and `tables::shapes` a pipeline's columns, which an expression's type reads.
//! `checks` proves what this says of measured cases.
//!
//! # Settled
//!
//! - `isempty` of a `guid` is the row of any other type (a null test): a
//!   `guid` is never `""`, so the row of a `string` gives the same.
//! - The first bin of `bin` is counted from the year 1, as measured: 7 days
//!   start on a Monday.
//! - `iff`, `case` and `coalesce` of a `dynamic` and a typed value have the
//!   typed value's type, as measured (`calls::builtin_type`).
//! - An argument of no known type in a sum is taken as the other side's type,
//!   or as what it holds (`values::sum`).
//!
//! "Kusto's analyser 12.4.1" is Microsoft's library of KQL's parser and type
//! checker, the one CI's oracle runs (`scripts/engine/oracles/kusto`): it says
//! which queries it refuses and of what type an expression is, never a value.
//! Where Kusto's engine refused a query, the emulator's answer is cited.
//!
//! # Known differences
//!
//! Where a module is known to differ from KQL and it is not being changed now,
//! the meaning allows KQL's answer or exactly the other, and the item says so
//! with "Known difference (#5624)":
//!
//! - a `dynamic` beside a number, a `bool` or a time in `iff`, `case` or
//!   `coalesce` may stay as it is (`calls::taken`);
//! - a text in JSON that looks like a time or a `guid` may stay the text it is
//!   (`values::either_revived`);
//! - a `null` at `extract_json`'s path may read as absent, and a number, list
//!   or bag there may be written as a module writes it (`calls::at_path`);
//! - `extract` with `typeof(dynamic)` may give the group's text where KQL reads JSON in it, after
//!   `summarize`, `join`, `sort` and the like (`calls::extracted_dynamic`);
//! - a `decimal` is a `real`, so `tostring(todecimal(1))` may be "1.0"
//!   (`of_a_decimal`), and any `real` as a text may be the box of `tostring`
//!   (`values::converted`);
//! - a `real` column may be missed by a searched number that is written with a
//!   point or an exponent (`texts::star_column`);
//! - of a `""` that the query writes, `in` a list with a null may be false
//!   (`texts::null_said`);
//! - a null may not be `in` a table's `dynamic(null)`, where Kusto gives null
//!   (`texts::equals_member`);
//! - a `dynamic` string that the query writes may be parsed by `parse_json`
//!   (`calls::parsed`);
//! - past 64 bits KQL's `long` wraps round, where a module gives null, as the
//!   `arithmetic` rows of the profile say: null is allowed where the sum of
//!   some run of consecutive terms of a sum of whole numbers leaves 64 bits,
//!   whatever grouping a module adds in, and so is KQL's wrapped sum
//!   (`long_sum`);
//! - so it is with the `sum` of a group's whole numbers, and the `sum` of a
//!   `real` is either the exact sum rounded once, null past the greatest double,
//!   or KQL's, which adds one double after another and may come to an infinity
//!   (`tables::grouped::one_value`);
//! - `avg`, `stdev` and `variance` are the exact ones rounded once, where KQL
//!   adds doubles, past the greatest of them too, and rounds a variance to ten
//!   digits after the point; a sum of lengths of time past 106,751 days is null,
//!   where KQL still has it (`tables::grouped::one_value`);
//! - KQL's `==` and `!=` with an `int` on the left read a `long` or a `dynamic`
//!   at the right by its low 32 bits (`int(5) == 4294967301` is true), where a
//!   module may compare the whole number (`values::compared`); `in` beside an
//!   `int`, which nobody measured, may be either too;
//! - there a `real` constant past an `int`'s range is read as the nearest `int`
//!   by KQL, and may be read by its own value (`values::compared_to`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::tree::{
    Argument, Body, Call, Expr, Function, Name, Of, Primary, Says, Set, Sign, Stands, Tabular,
};
#[cfg(verus_keep_ghost)]
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, all_of, any_of, not_of, only};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just, told_truth, told_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Event, Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(super) mod calls;
#[cfg(verus_keep_ghost)]
mod checks;
#[cfg(verus_keep_ghost)]
pub(super) mod tables;
#[cfg(verus_keep_ghost)]
pub(super) mod texts;
#[cfg(verus_keep_ghost)]
pub(super) mod times;
#[cfg(verus_keep_ghost)]
pub(super) mod values;

#[cfg(verus_keep_ghost)]
use values::{anything, anything_said};

verus! {

/// The rows of a group, as an aggregate reads them.
pub(super) ghost struct Members {
    pub(super) of: Seq<Record>,
    /// Whether each aggregate reads them in an order that the engine picks then.
    pub(super) free: bool,
}

/// What an expression is asked of.
pub(super) ghost struct Asked {
    /// What the environment answers where nobody else can say.
    pub(super) env: Env,
    /// The rows of the profile that the query is lowered with.
    pub(super) rows: RowsSay,
    /// The tokenizers a module declares by itself.
    pub(super) own: Map<Text, Text>,
    /// The time of the run, which `now()` is.
    pub(super) now: int,
    /// The row's columns, as a module keeps them.
    pub(super) row: Record,
    /// The columns that are known of the row, with their types.
    pub(super) columns: Seq<(Text, Type)>,
    /// Whether the row may have other columns.
    pub(super) open: bool,
    /// The name a column has in the row, where it is not its own.
    pub(super) stored: Map<Text, Text>,
    /// What the numbers of `Stands::Given` stand for.
    pub(super) given: Map<nat, Bound>,
    /// The rows of a `join`'s two sides, where `$left` (`true`) and `$right`
    /// (`false`) read them: in its `on` alone.
    pub(super) sides: Map<bool, Side>,
    /// The rows of the group an aggregate is asked of, in `summarize`.
    pub(super) group: Option<Members>,
    /// The rows a function that reads others is asked of, where a `serialize`,
    /// a `sort` or a `top` gives them an order: all of them, and the number of
    /// this one.
    pub(super) around: Option<(Seq<Record>, int)>,
    /// The events the run sees, of every table of the workspace: a table that
    /// the query names gives those whose source has its name.
    pub(super) events: Seq<Event>,
    /// The columns of each table that the catalogue publishes, with their
    /// types; none of a table it does not know, or knows only in part.
    pub(super) catalog: spec_fn(Text) -> Option<Seq<(Text, Type)>>,
    /// Of a table that the catalogue does not know in full, the columns it does
    /// have for it: none for a table nobody published. `None` of a name that is
    /// no one table: a parser's, or one with `*`.
    pub(super) listed: spec_fn(Text) -> Option<Seq<(Text, Type)>>,
    /// The columns of an event that are the module's own, by their names in
    /// KQL ("fields": `TimeGenerated`, or `Timestamp` in advanced hunting, is
    /// `$time`, `Type` is `$source`).
    pub(super) fields: Map<Text, Text>,
    /// The names that the query, or who reads its rows, writes. What a column
    /// of another name holds nobody can tell.
    pub(super) names: vstd::set::Set<Text>,
    /// Those of them that say by their ending that a table has such a column, one after the
    /// other: not one that the query first gives to the lists or the number of an `mv-expand`
    /// or an `mv-apply`.
    pub(super) spelled: Seq<Text>,
    /// The names that the query reads before any `mv-expand` or `mv-apply` gives them, if one
    /// does: each of these is a column of a table that may have others than are known.
    pub(super) told: vstd::set::Set<Text>,
    /// The table that each `let` of one stands for, by where the query writes it.
    pub(super) lets: Map<int, Tabular>,
    /// The bodies of a `toscalar` or an `in (T)` that the reader of the theorem has shown to be
    /// covered, with what the numbers of `Stands::Given` stand for where each is read. No
    /// meaning looks at it ([`super::sourced::sound`]).
    pub(super) reads: spec_fn(Map<nat, Bound>, Tabular) -> bool,
}

/// One row of a side of a `join`, with what is known of its columns.
pub(super) ghost struct Side {
    /// The row.
    pub(super) row: Record,
    /// Its known columns, with their types.
    pub(super) columns: Seq<(Text, Type)>,
    /// Whether it may have others.
    pub(super) open: bool,
    /// The name a column has in it, where it is not its own.
    pub(super) stored: Map<Text, Text>,
}

/// What a parameter or a name of rows stands for.
pub(super) ghost enum Bound {
    /// A value's outcomes, with its type and, where the query settles it, what it is
    /// ([`constant`]).
    Value(Comes, Type, Option<Value>),
    /// A table.
    Table(Tabled),
}

/// A table, as far as an expression reads one.
pub(super) ghost struct Tabled {
    /// Its columns, in their order.
    pub(super) columns: Seq<(Text, Type)>,
    /// Whether it may have others.
    pub(super) open: bool,
    /// The name a column has in its rows, where it is not its own.
    pub(super) stored: Map<Text, Text>,
    /// Its rows, in each order that KQL may give them.
    pub(super) may: spec_fn(Fate<Seq<Record>>) -> bool,
    /// What the numbers of `Stands::Given` stand for after it: what was given
    /// before it, with the rows that each `as` in it names.
    pub(super) given: Map<nat, Bound>,
    /// Whether what its column `$table` holds is left open here, since nobody writes that name: the
    /// rows have something there, and nothing says what. A later
    /// `* has` or `search` looks in that column and `distinct *` counts it, so none of them is
    /// covered after it ([`super::found_alone::looks_by_name`]).
    pub(super) untold: bool,
    /// Whether a `sort` or a `top` put its rows in an order and nothing took it since. "If the
    /// input to the `summarize` operator isn't sorted, the order of elements in the resulting
    /// array is undefined", and of `take` "there is no guarantee which records are returned,
    /// unless the source data is sorted". Stages that go row by row keep it: "many tabular
    /// operators serialize output whenever the input is already serialized".
    pub(super) sorted: bool,
    /// The parameters that a plan giving this table is given; None: any. No part of what KQL
    /// says: no meaning reads it.
    pub(super) beside: Option<Map<Text, Value>>,
}

/// What an expression is asked of where no row is.
pub(super) open spec fn outside(q: Asked) -> Asked {
    Asked {
        row: Seq::empty(),
        columns: Seq::empty(),
        open: false,
        stored: Map::empty(),
        sides: Map::empty(),
        around: None,
        group: None,
        ..q
    }
}

/// The type of a column, by the first of the columns that has the name.
pub(super) open spec fn found(columns: Seq<(Text, Type)>, name: Text) -> Option<Type>
    decreases columns.len(),
{
    if columns.len() == 0 {
        None
    } else if columns[0].0 == name {
        Some(columns[0].1)
    } else {
        found(columns.drop_first(), name)
    }
}

/// The name a column has in a row. The tree has it as a module does already: one that begins
/// with `$` with two (`tree`).
pub(super) open spec fn kept_as(stored: Map<Text, Text>, name: Text) -> Text {
    if stored.dom().contains(name) {
        stored[name]
    } else {
        name
    }
}

/// The name of a column where it is no column's: in the name that Kusto makes of it (`max_$y` of
/// `max(['$y'])`), with the one `$` that the query writes.
pub(super) open spec fn shown(name: Text) -> Text {
    if name.len() > 1 && name[0] == '$' && name[1] == '$' {
        name.skip(1)
    } else {
        name
    }
}

// ------------------------------------------------------------------ types
/// Whether a value of a type may be of several.
pub(super) open spec fn loose(t: Type) -> bool {
    t == Type::Dyn || t == Type::Unknown
}

/// Whether a type is a whole number's.
pub(super) open spec fn whole_type(t: Type) -> bool {
    t == Type::Int || t == Type::Long
}

/// Whether a type is a number's.
pub(super) open spec fn number_type(t: Type) -> bool {
    t == Type::Int || t == Type::Long || t == Type::Real
}

/// The type of one of two values: the typed side wins over a loose one.
pub(super) open spec fn either_type(a: Type, b: Type) -> Type {
    if a == b {
        a
    } else if whole_type(a) && whole_type(b) {
        Type::Long
    } else if number_type(a) && number_type(b) {
        Type::Real
    } else if loose(a) && loose(b) {
        Type::Dyn
    } else if loose(a) {
        b
    } else if loose(b) {
        a
    } else {
        Type::Unknown
    }
}

/// The type a name of KQL says.
pub(super) open spec fn type_named(name: Text) -> Type {
    if name == "string"@ {
        Type::Str
    } else if name == "int"@ || name == "int32"@ {
        Type::Int
    } else if name == "long"@ || name == "int64"@ {
        Type::Long
    } else if name == "real"@ || name == "double"@ || name == "decimal"@ {
        Type::Real
    } else if name == "bool"@ || name == "boolean"@ {
        Type::Bool
    } else if name == "datetime"@ || name == "date"@ {
        Type::Time
    } else if name == "timespan"@ || name == "time"@ {
        Type::Span
    } else if name == "guid"@ || name == "uuid"@ || name == "uniqueid"@ {
        Type::Guid
    } else if name == "dynamic"@ {
        Type::Dyn
    } else {
        Type::Unknown
    }
}

/// The type of the sum, difference, product, quotient or rest of two values:
/// "real if one is", a whole number otherwise (a `long`, as measured, also of
/// two `int`s), and times as KQL counts them. `datetime + dynamic` is a
/// `datetime`, the `dynamic` being a span there.
pub(super) open spec fn result_type(sign: Sign, a: Type, b: Type) -> Type {
    let moves = sign == Sign::Plus && ((a == Type::Time && loose(b)) || (loose(a) && b
        == Type::Time));
    // A loose side is taken as the other's type.
    let (a, b) = (
        if loose(a) {
            b
        } else {
            a
        },
        if loose(b) {
            a
        } else {
            b
        },
    );
    if moves {
        Type::Time
    } else if a == Type::Time && b == Type::Time {
        Type::Span
    } else if a == Type::Time || b == Type::Time {
        Type::Time
    } else if a == Type::Span && b == Type::Span {
        if sign == Sign::Over {
            Type::Real
        } else {
            Type::Span
        }
    } else if a == Type::Span || b == Type::Span {
        Type::Span
    } else if a == Type::Real || b == Type::Real {
        Type::Real
    } else if loose(a) || loose(b) {
        either_type(a, b)
    } else {
        Type::Long
    }
}

/// The type KQL gives an expression: a column's first, then a `let`'s, then a
/// parameter's.
pub(super) open spec fn type_of(q: Asked, e: Expr) -> Type
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Among(..)
        | Says::Between(..) => Type::Bool,
        Says::Chain(first, rest) => chain_type(q, e, rest@.len()),
        // As measured (#5669, 28 December 2026), `-x` of an `int` that the
        // query does not settle is a `long`; Kusto's analyser 12.4.1 types `+x`
        // alike: `long` of an `int` column, `int` of `int(5)`.
        Says::Minus(a) | Says::Plus(a) => if type_of(q, *a) == Type::Int && constant(
            q,
            *a,
        ) is None {
            Type::Long
        } else {
            type_of(q, *a)
        },
        Says::Member(..) | Says::Index(..) => Type::Dyn,
        Says::Call(c) => call_type(q, e),
        Says::Scalar(t) => {
            let columns = tables::shapes::shape(outside(q), *t).columns;
            if columns.len() > 0 {
                columns[0].1
            } else {
                Type::Unknown
            }
        },
        Says::Name(n) => match found(q.columns, n.text@) {
            Some(ty) => ty,
            None => match n.stands {
                Stands::Let(l) => match l.of {
                    Of::Value(v) => type_of(outside(q), v),
                    Of::Unset(ty) => ty,
                    _ => Type::Unknown,
                },
                Stands::Given(k) => if q.given.dom().contains(k as nat) {
                    match q.given[k as nat] {
                        Bound::Value(_, ty, _) => ty,
                        Bound::Table(_) => Type::Unknown,
                    }
                } else {
                    Type::Unknown
                },
                Stands::Nothing => Type::Unknown,
            },
        },
        Says::Literal(literal) => match literal.value {
            Some((_, ty)) => ty,
            None => Type::Unknown,
        },
        Says::Dynamic(_) => Type::Dyn,
        Says::Side(left, name) => if q.sides.dom().contains(left) {
            match found(q.sides[left].columns, name@) {
                Some(ty) => ty,
                None => Type::Unknown,
            }
        } else {
            Type::Unknown
        },
        Says::Star | Says::Unread(_) => Type::Unknown,
    }
}

/// The type of the first value of a chain and the `n` after it.
pub(super) open spec fn chain_type(q: Asked, e: Expr, n: nat) -> Type
    decreases e, 0nat, n + 1,
{
    match e.says {
        Says::Chain(first, rest) => if 0 < n <= rest@.len() {
            result_type(
                rest@[n - 1].0,
                chain_type(q, e, (n - 1) as nat),
                type_of(q, rest@[n - 1].1),
            )
        } else {
            type_of(q, *first)
        },
        _ => Type::Unknown,
    }
}

/// The type of an argument that is a value.
pub(super) open spec fn argument_type(q: Asked, e: Expr, i: int) -> Type
    decreases e, 0nat, 0nat,
{
    match e.says {
        Says::Call(c) => if 0 <= i < c.args@.len() {
            match c.args@[i] {
                Argument::Of(a) => type_of(q, a),
                _ => Type::Unknown,
            }
        } else {
            Type::Unknown
        },
        _ => Type::Unknown,
    }
}

/// The type of a call: a function of the query's own gives its body's, a
/// function of KQL what its page or its row says.
pub(super) open spec fn call_type(q: Asked, e: Expr) -> Type
    decreases e, 0nat, 2nat,
{
    match e.says {
        Says::Call(c) => match own_function(c) {
            Some(f) => match f.body {
                Body::Value(v) => type_of(
                    Asked { given: declared(q, f, f.takes@.len()), ..outside(q) },
                    v,
                ),
                _ => Type::Unknown,
            },
            // Of a group, the type that the aggregate gives: `count() * 2` is a `long`.
            None => if q.group is Some && tables::grouped::is_aggregate(c.name@) {
                tables::grouped::aggregate_type(c.name@, tables::grouped::first_type(q, e))
            } else {
                calls::builtin_type(
                    q.rows,
                    c.name@,
                    argument_types(q, e),
                    if c.args@.len() > 0 {
                        constant_argument(q, c, 0)
                    } else {
                        None
                    },
                    calls::typed_by(c.args@),
                    q.columns,
                )
            },
        },
        _ => Type::Unknown,
    }
}

/// The function of the query's own that a call is of.
pub(super) open spec fn own_function(c: Call) -> Option<Function> {
    match c.stands {
        Stands::Let(l) => match l.of {
            Of::Function(f) => Some(f),
            _ => None,
        },
        _ => None,
    }
}

/// The first `n` parameters of a function by their declared types alone.
pub(super) open spec fn declared(q: Asked, f: Function, n: nat) -> Map<nat, Bound>
    decreases n,
{
    if 0 < n <= f.takes@.len() {
        let p = f.takes@[n - 1];
        declared(q, f, (n - 1) as nat).insert(
            p.number as nat,
            Bound::Value(
                anything(),
                match p.ty {
                    Some(ty) => ty,
                    None => Type::Unknown,
                },
                None,
            ),
        )
    } else {
        q.given
    }
}

// ------------------------------------------------------------------ unknown types
/// Whether a value is, or counts with, a column of no known type. KQL takes the
/// type of such arithmetic from the table, so what [`result_type`] says of it
/// may not be what KQL has.
pub(super) open spec fn unsure(q: Asked, e: Expr) -> bool
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::Name(n) => found(q.columns, n.text@) == Some(Type::Unknown) || (found(
            q.columns,
            n.text@,
        ) is None && n.stands is Nothing && q.open),
        Says::Minus(a) => unsure(q, *a),
        Says::Plus(a) => unsure(q, *a),
        Says::Chain(first, rest) => unsure(q, *first) || unsure_after(q, e, rest@.len()),
        _ => false,
    }
}

/// The same of the `n` values after the first of a chain.
pub(super) open spec fn unsure_after(q: Asked, e: Expr, n: nat) -> bool
    decreases e, 0nat, n,
{
    match e.says {
        Says::Chain(first, rest) => 0 < n <= rest@.len() && (unsure(q, rest@[n - 1].1)
            || unsure_after(q, e, (n - 1) as nat)),
        _ => false,
    }
}

/// Whether an expression is arithmetic whose type is only a guess, which a
/// comparison may then take as of no known type.
pub(super) open spec fn guessed(q: Asked, e: Expr) -> bool {
    (e.says is Chain || e.says is Minus || e.says is Plus) && unsure(q, e)
}

// ------------------------------------------------------------------ constants
/// The value of an expression that the query itself settles: a literal, a
/// minus of one, or a name that a `let` gives such a value.
pub(super) open spec fn constant(q: Asked, e: Expr) -> Option<Value>
    decreases e,
{
    match e.says {
        Says::Literal(literal) => match literal.value {
            Some((c, _)) => values::written(c),
            None => None,
        },
        Says::Dynamic(c) => values::written(c),
        Says::Minus(a) => match constant(q, *a) {
            Some(Value::Int(n)) => Some(Value::Int(-n)),
            Some(Value::Duration(n)) => Some(Value::Duration(-n)),
            _ => None,
        },
        Says::Name(n) => if found(q.columns, n.text@) is None {
            match n.stands {
                Stands::Let(l) => match l.of {
                    Of::Value(v) => constant(outside(q), v),
                    _ => None,
                },
                // An argument that the query settles.
                Stands::Given(k) => if q.given.dom().contains(k as nat) {
                    match q.given[k as nat] {
                        Bound::Value(_, _, c) => c,
                        Bound::Table(_) => None,
                    }
                } else {
                    None
                },
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// The same of an argument of a call.
pub(super) open spec fn constant_argument(q: Asked, c: Call, i: int) -> Option<Value> {
    if 0 <= i < c.args@.len() {
        match c.args@[i] {
            Argument::Of(a) => constant(q, a),
            _ => None,
        }
    } else {
        None
    }
}

// ------------------------------------------------------------------ names
/// What a column of the row comes to. "A `string` is never null: an absent one
/// is \"\"." Of a column of no known type either may be, for the profile leaves
/// "column-type" open. A loose one comes to what it holds, or to its element
/// where it holds a list of one ([`values::reading`]).
pub(super) open spec fn read(q: Asked, name: Text, ty: Type) -> Comes {
    let held = column(Value::Map(q.row), kept_as(q.stored, name));
    let v = one(held);
    if v is Missing && ty == Type::Str {
        just(Value::Str(Seq::empty()))
    } else if v is Missing && ty == Type::Unknown {
        // A column that holds a list of a null has that list, read as the row has it.
        |f: Fate<Value>|
            f == Ok::<Value, Stop>(Value::Missing) || f == Ok::<Value, Stop>(
                Value::Str(Seq::empty()),
            ) || (held is List && f == Ok::<Value, Stop>(held))
    } else {
        values::held_as(held, ty)
    }
}

/// Whether the query itself writes what an expression comes to, so that no
/// column holds it and it is read one way alone.
pub(super) open spec fn written_here(q: Asked, e: Expr) -> bool
    decreases e,
{
    match e.says {
        Says::Literal(_) | Says::Dynamic(_) => true,
        Says::Minus(a) => written_here(q, *a),
        Says::Plus(a) => written_here(q, *a),
        Says::Member(a, _) => written_here(q, *a),
        Says::Index(a, _) => written_here(q, *a),
        Says::Name(n) => found(q.columns, n.text@) is None && match n.stands {
            Stands::Let(l) => match l.of {
                Of::Value(v) => written_here(outside(q), v),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// The same of an argument of a call.
pub(super) open spec fn written_argument(q: Asked, c: Call, i: int) -> bool {
    0 <= i < c.args@.len() && match c.args@[i] {
        Argument::Of(a) => written_here(q, a),
        _ => false,
    }
}

// ------------------------------------------------------------------ values
/// Whether an expression is a test by its shape.
pub(super) open spec fn is_test(e: Expr) -> bool {
    e.says is All || e.says is Any || e.says is Not || e.says is Compare || e.says is Among
        || e.says is Between
}

/// What an expression comes to as a value.
pub(super) open spec fn value(q: Asked, e: Expr) -> Comes
    decreases e, 2nat, 0nat,
{
    if is_test(e) {
        told_value(shaped(q, e))
    } else {
        plain(q, e)
    }
}

/// What an expression comes to as a test: of one that is no test by its shape,
/// its value read as a `bool`.
pub(super) open spec fn test(q: Asked, e: Expr) -> May
    decreases e, 2nat, 0nat,
{
    if is_test(e) {
        shaped(q, e)
    } else {
        told_truth(values::converted(q, plain(q, e), type_of(q, e), Type::Bool))
    }
}

/// "`where` drops what is not true": whether it may keep the row.
pub(super) open spec fn kept(may: May) -> spec_fn(Fate<bool>) -> bool {
    |f: Fate<bool>|
        exists|t: Fate<Truth>| #[trigger]
            may(t) && f == match t {
                Ok(t) => Ok(t is True),
                Err(stop) => Err(stop),
            }
}

/// Whether a member of a list is a column of the row.
pub(super) open spec fn names_column(q: Asked, m: Expr) -> bool {
    m.says matches Says::Name(n) && found(q.columns, n.text@) is Some
}

/// Whether a member of a list, `first` of it or not, makes Kusto refuse `in`
/// beside a left side of this type, as far as is sure from the member. Beside a
/// `dynamic`: a column of whole numbers or `guid`s, and such a literal as the
/// first member, which decides for the constants after it. Beside a whole
/// number: a `dynamic` column, and a `dynamic` literal that is neither a list
/// nor null. What a call gives may be a list, so it is not said.
///
/// The refusals are the engine's: Microsoft's Kusto emulator refused
/// `dynamic in (guid)`, `dynamic in (int)` and `int in (dynamic)` when it was
/// asked for #5669 (comment 8149406306, item 7, 28 December 2026). Which
/// members decide (a column, the first literal, a list or null) is how this
/// reads those answers, not a measurement of each member;
/// `checks::lemma_first_member_decides` and `lemma_in_a_dynamic_null` state it.
/// Kusto's analyser 12.4.1 accepts every one of them, so it is no witness
/// here.
pub(super) open spec fn refused_member(q: Asked, left: Type, m: Expr, first: bool) -> bool {
    let ty = type_of(q, m);
    ||| left == Type::Dyn && (whole_type(ty) || ty == Type::Guid) && (names_column(q, m) || (first
        && m.says is Literal))
    ||| whole_type(left) && ty == Type::Dyn && (names_column(q, m) || (m.says matches Says::Dynamic(
        c,
    ) && values::written(c) matches Some(v) && !(v is List) && !(v is Missing)))
}

/// Whether `in` over a spelt-out list is one Kusto refuses.
pub(super) open spec fn refused_among(q: Asked, op: Text, left: Type, set: Set) -> bool {
    (op == "in"@ || op == "!in"@ || op == "in~"@ || op == "!in~"@) && match set {
        Set::Listed(of) => exists|i: int|
            0 <= i < of@.len() && refused_member(q, left, #[trigger] of@[i], i == 0),
        _ => false,
    }
}

/// The tests that `and` or `or` joins, in their order.
pub(super) open spec fn tests(q: Asked, e: Expr) -> Seq<May>
    decreases e, 0nat, 0nat,
{
    match e.says {
        Says::All(of) | Says::Any(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    test(q, of@[i])
                } else {
                    anything_said()
                },
        ),
        _ => Seq::empty(),
    }
}

/// The tests: "the connectives are three-valued".
pub(super) open spec fn shaped(q: Asked, e: Expr) -> May
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::All(_) => all_of(tests(q, e)),
        Says::Any(_) => any_of(tests(q, e)),
        // "`not(a)`": of anything but one value Kusto refuses the call.
        Says::Not(call) => if call.args@.len() == 1 {
            match call.args@[0] {
                Argument::Of(of) => not_of(test(q, of)),
                _ => anything_said(),
            }
        } else {
            anything_said()
        },
        Says::Compare(op, left, right) => if left.says is Star {
            texts::star(q, op@, value(q, *right), type_of(q, *right), constant(q, *right))
        } else if right.says is Star {
            anything_said()
        } else if op@ == "matches regex"@ {
            texts::matches_regex(q, value(q, *left), type_of(q, *left), constant(q, *right))
        } else if texts::text_operator(op@) is Some {
            texts::on_text(
                q,
                op@,
                value(q, *left),
                type_of(q, *left),
                value(q, *right),
                type_of(q, *right),
                constant(q, *right),
            )
        } else if values::equality(op@) && type_of(q, *left) == Type::Dyn && type_of(q, *right)
            == Type::Dyn {
            // Kusto refuses it: the emulator, asked for #5669 (comment
            // 8149406306, item 7, 28 December 2026). Kusto's analyser 12.4.1
            // accepts `d == d`, so the refusal is the engine's.
            anything_said()
        } else {
            let typed = values::compared_sides(
                q,
                op@,
                value(q, *left),
                type_of(q, *left),
                constant(q, *left),
                value(q, *right),
                type_of(q, *right),
                constant(q, *right),
            );
            if guessed(q, *left) {
                let unknown = values::compared(
                    q,
                    op@,
                    value(q, *left),
                    Type::Unknown,
                    value(q, *right),
                    type_of(q, *right),
                );
                |t: Fate<Truth>| typed(t) || unknown(t)
            } else {
                typed
            }
        },
        Says::Among(op, left, set) => if left.says is Star {
            texts::star_among(q, op@, members(q, e))
        } else if refused_among(q, op@, type_of(q, *left), set) {
            anything_said()
        } else {
            let typed = texts::among(
                q,
                op@,
                value(q, *left),
                type_of(q, *left),
                constant(q, *left),
                members(q, e),
            );
            if guessed(q, *left) {
                let unknown = texts::among(
                    q,
                    op@,
                    value(q, *left),
                    Type::Unknown,
                    constant(q, *left),
                    members(q, e),
                );
                |t: Fate<Truth>| typed(t) || unknown(t)
            } else {
                typed
            }
        },
        // `a between (b .. c)` is `a >= b and a <= c`, and `a` is read twice. A
        // `datetime` may end a span after its start: `t between (b .. 1d)`.
        // Each constant may be read while translating, as beside `>=` and `<=`.
        Says::Between(op, of, low, high) => {
            let (a, ta, ca) = (value(q, *of), type_of(q, *of), constant(q, *of));
            let (lo, tlo) = (value(q, *low), type_of(q, *low));
            let span = type_of(q, *high) == Type::Span && (ta == Type::Time || (loose(ta) && tlo
                == Type::Time));
            let hi = if span {
                values::sum(q, Sign::Plus, lo, tlo, value(q, *high), Type::Span, None)
            } else {
                value(q, *high)
            };
            let thi = if span {
                Type::Time
            } else {
                type_of(q, *high)
            };
            let chi = if span {
                None
            } else {
                constant(q, *high)
            };
            let within = all_of(
                seq![
                    values::compared_sides(q, ">="@, a, ta, ca, lo, tlo, constant(q, *low)),
                    values::compared_sides(q, "<="@, a, ta, ca, hi, thi, chi),
                ],
            );
            // Kusto refuses a `dynamic` bound: the emulator (#5669, comment
            // 8149406306, item 7), and Kusto's analyser 12.4.1 (KS141 of
            // `i between (d .. 5)` and `i between (1 .. d)`).
            if type_of(q, *low) == Type::Dyn || type_of(q, *high) == Type::Dyn {
                anything_said()
            } else if op@ == "between"@ {
                within
            } else if op@ == "!between"@ {
                not_of(within)
            } else {
                anything_said()
            }
        },
        _ => anything_said(),
    }
}

/// Every expression that is no test by its shape.
pub(super) open spec fn plain(q: Asked, e: Expr) -> Comes
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Among(..)
        | Says::Between(..) => anything(),
        Says::Chain(first, rest) => if adds_whole(e) {
            values::either(chain(q, e, rest@.len()), long_sum(q, e))
        } else {
            chain(q, e, rest@.len())
        },
        Says::Minus(a) => values::negated(value(q, *a), type_of(q, *a)),
        Says::Plus(a) => value(q, *a),
        Says::Member(a, name) => values::member(
            value(q, *a),
            type_of(q, *a),
            written_here(q, *a),
            name@,
        ),
        // "`$left.a`, `$right.a`": the column of the row of that side. Kusto
        // refuses them outside a `join`'s or a `lookup`'s `on` (the join
        // operator's page: "denoted as `$left`").
        Says::Side(left, name) => if q.sides.dom().contains(left) {
            let side = q.sides[left];
            let at = Asked {
                row: side.row,
                columns: side.columns,
                open: side.open,
                stored: side.stored,
                ..q
            };
            match found(side.columns, name@) {
                Some(ty) => read(at, name@, ty),
                None => if side.open {
                    read(at, name@, Type::Unknown)
                } else {
                    anything()
                },
            }
        } else {
            anything()
        },
        Says::Index(a, at) => {
            let element = values::indexed(
                value(q, *a),
                type_of(q, *a),
                written_here(q, *a),
                value(q, *at),
            );
            if type_of(q, *at) == Type::Bool {
                // `d[true]` is `d[1]`, which a module may also decline.
                values::either(element, values::by_box(q, "[]"@, seq![value(q, *a), value(q, *at)]))
            } else {
                element
            }
        },
        Says::Call(_) => call(q, e),
        // "`toscalar`" of rows that no row of the stage around it reads.
        Says::Scalar(t) => values::scalar_of(tables::tabled(outside(q), *t)),
        Says::Name(n) => match found(q.columns, n.text@) {
            Some(ty) => read(q, n.text@, ty),
            None => match n.stands {
                Stands::Let(l) => match l.of {
                    Of::Value(v) => value(outside(q), v),
                    // "A query parameter": the value the run is given, which
                    // the query does not say.
                    Of::Unset(_) => values::by_box(q, n.text@, Seq::empty()),
                    // Kusto refuses a table, or a function, where a value
                    // stands (the `let` statement's page).
                    _ => anything(),
                },
                Stands::Given(k) => if q.given.dom().contains(k as nat) {
                    match q.given[k as nat] {
                        Bound::Value(may, ..) => may,
                        // Kusto refuses rows where a value stands, as above.
                        Bound::Table(_) => anything(),
                    }
                } else {
                    // Nothing gives it: no query reads it so.
                    anything()
                },
                Stands::Nothing => if q.open {
                    read(q, n.text@, Type::Unknown)
                } else {
                    anything()
                },
            },
        },
        // A literal whose value nothing here reads is KQL's to say: the box
        // of a literal, asked of its text.
        Says::Literal(literal) => match literal.value {
            Some((c, _)) => match values::written(c) {
                Some(v) => just(v),
                None => values::by_box(q, "literal"@, seq![just(Value::Str(literal.strings@))]),
            },
            None => values::by_box(q, "literal"@, seq![just(Value::Str(literal.strings@))]),
        },
        Says::Dynamic(c) => match values::written(c) {
            Some(v) => values::either_revived(just(v)),
            None => values::by_box(q, "dynamic"@, Seq::empty()),
        },
        // Kusto refuses `*` as a value: only a search, `* has …` and their
        // like ([`texts::star`]) and a call's `*` (`Argument::Star`) read it.
        Says::Star => anything(),
        // One that no page here says: KQL's, the box of its name.
        Says::Unread(name) => values::by_box(q, name@, Seq::empty()),
    }
}

/// The first value of a chain with the `n` after it, from the left.
pub(super) open spec fn chain(q: Asked, e: Expr, n: nat) -> Comes
    decreases e, 0nat, n + 2,
{
    match e.says {
        Says::Chain(first, rest) => if 0 < n <= rest@.len() {
            values::sum(
                q,
                rest@[n - 1].0,
                chain(q, e, (n - 1) as nat),
                chain_type(q, e, (n - 1) as nat),
                value(q, rest@[n - 1].1),
                type_of(q, rest@[n - 1].1),
                constant(q, rest@[n - 1].1),
            )
        } else {
            value(q, *first)
        },
        _ => anything(),
    }
}

// ------------------------------------------------------------------ long sums
/// Whether a chain only adds and subtracts.
pub(super) open spec fn adds_whole(e: Expr) -> bool {
    match e.says {
        Says::Chain(_, rest) => forall|k: int|
            0 <= k < rest@.len() ==> (#[trigger] rest@[k]).0 == Sign::Plus || rest@[k].0
                == Sign::Minus,
        _ => false,
    }
}

/// The values of a chain's terms with their signs: the first as it is, each
/// after it with the sign before it.
pub(super) open spec fn signed(e: Expr, vs: Seq<int>) -> Seq<int> {
    match e.says {
        Says::Chain(_, rest) => Seq::new(
            vs.len(),
            |k: int|
                if k > 0 && k - 1 < rest@.len() && rest@[k - 1].0 == Sign::Minus {
                    -vs[k]
                } else {
                    vs[k]
                },
        ),
        _ => vs,
    }
}

/// The sum of the terms from the one at `i` to the one before `j`.
pub(super) open spec fn run_sum(terms: Seq<int>, i: int, j: int) -> int
    decreases j - i,
{
    if i < j && 0 <= j - 1 < terms.len() {
        run_sum(terms, i, j - 1) + terms[j - 1]
    } else {
        0
    }
}

/// Whether a whole number has no room in a `long`.
pub(super) open spec fn past_64_bits(n: int) -> bool {
    n < -0x8000_0000_0000_0000int || n >= 0x8000_0000_0000_0000int
}

/// A whole number wrapped round to 64 bits, as KQL's `long` is.
pub(super) open spec fn wrapped_long(n: int) -> int {
    let m = 0x1_0000_0000_0000_0000int;
    let r = (n + 0x8000_0000_0000_0000int) % m;
    r - 0x8000_0000_0000_0000int
}

/// Whether `vs` are whole numbers that a chain's values may come to (so this
/// is only of sums of whole numbers), some run
/// of consecutive terms of which has a sum past 64 bits.
pub(super) open spec fn overflows(q: Asked, e: Expr, vs: Seq<int>) -> bool
    decreases e, 0nat, 4nat,
{
    match e.says {
        Says::Chain(first, rest) => {
            &&& vs.len() == rest@.len() + 1
            &&& value(q, *first)(Ok(Value::Int(vs[0])))
            &&& forall|k: int|
                0 <= k < rest@.len() ==> value(q, (#[trigger] rest@[k]).1)(
                    Ok(Value::Int(vs[k + 1])),
                )
            &&& exists|i: int, j: int|
                0 <= i < j <= vs.len() && #[trigger] past_64_bits(run_sum(signed(e, vs), i, j))
        },
        _ => false,
    }
}

/// Known difference (#5624): of a sum of whole numbers KQL's `long` wraps
/// round past 64 bits, and a module gives null. Both are allowed wherever the
/// sum of some run of consecutive terms leaves 64 bits, whatever grouping a
/// module adds in.
pub(super) open spec fn long_sum(q: Asked, e: Expr) -> Comes
    decreases e, 0nat, 5nat,
{
    |f: Fate<Value>|
        exists|vs: Seq<int>| #[trigger]
            overflows(q, e, vs) && (f == Ok::<Value, Stop>(Value::Missing) || f == Ok::<
                Value,
                Stop,
            >(Value::Int(wrapped_long(run_sum(signed(e, vs), 0, vs.len() as int)))))
}

// ------------------------------------------------------------------ sets
/// The table that a member of a set names, if it names one.
pub(super) open spec fn table_named(q: Asked, x: Expr) -> Option<Tabled>
    decreases x, 0nat, 0nat,
{
    match x.says {
        Says::Name(n) => if found(q.columns, n.text@) is Some {
            None
        } else {
            match n.stands {
                Stands::Given(k) => if q.given.dom().contains(k as nat) {
                    match q.given[k as nat] {
                        Bound::Table(t) => Some(t),
                        _ => None,
                    }
                } else {
                    None
                },
                Stands::Let(l) => match l.of {
                    Of::Table(t) => Some(
                        tables::tabled(tables::let_asks(q, l.at.start as int, t), t),
                    ),
                    _ => None,
                },
                Stands::Nothing => None,
            }
        },
        _ => None,
    }
}

/// What `in` and its like look in: each member with its type. A list gives its
/// elements, a table the values of its first column.
pub(super) open spec fn members(q: Asked, e: Expr) -> texts::Members
    decreases e, 0nat, 2nat,
{
    match e.says {
        Says::Among(_, _, set) => match set {
            Set::Listed(of) => if of@.len() == 1 && table_named(q, of@[0]) is Some {
                texts::column_members(table_named(q, of@[0])->0)
            } else {
                texts::listed_members(member_values(q, e), member_kinds(q, e))
            },
            // `in (l)` reads as a table; of a `let` of a value that the query settles it is a
            // list of that one value.
            Set::Table(t) => {
                let rows = texts::column_members(tables::tabled(outside(q), *t));
                if t.stages@.len() != 0 {
                    rows
                } else {
                    match (*t.source).is {
                        Primary::Named(n) => if found(q.columns, n.text@) is Some {
                            rows
                        } else {
                            match n.stands {
                                Stands::Let(l) => match l.of {
                                    Of::Value(v) => if constant(outside(q), v) is Some {
                                        texts::listed_members(
                                            seq![value(outside(q), v)],
                                            seq![(type_of(outside(q), v), true)],
                                        )
                                    } else {
                                        rows
                                    },
                                    _ => rows,
                                },
                                _ => rows,
                            }
                        },
                        _ => rows,
                    }
                }
            },
        },
        _ => |m: Fate<Seq<texts::Member>>| true,
    }
}

/// What each member of a list comes to. A `dynamic` literal in the list keeps
/// its texts, as measured: `s in (dynamic(["2024-01-02"]))` is true of
/// "2024-01-02".
pub(super) open spec fn member_values(q: Asked, e: Expr) -> Seq<Comes>
    decreases e, 0nat, 1nat,
{
    match e.says {
        Says::Among(_, _, set) => match set {
            Set::Listed(of) => Seq::new(
                of@.len(),
                |i: int|
                    if 0 <= i < of@.len() {
                        match of@[i].says {
                            Says::Dynamic(c) if values::written(c) is Some => just(
                                values::written(c)->0,
                            ),
                            _ => value(q, of@[i]),
                        }
                    } else {
                        values::anything()
                    },
            ),
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// The type of each member, and whether the query writes it.
pub(super) open spec fn member_kinds(q: Asked, e: Expr) -> Seq<(Type, bool)>
    decreases e, 0nat, 1nat,
{
    match e.says {
        Says::Among(_, _, set) => match set {
            Set::Listed(of) => Seq::new(
                of@.len(),
                |i: int|
                    if 0 <= i < of@.len() {
                        (type_of(q, of@[i]), constant(q, of@[i]) is Some)
                    } else {
                        (Type::Unknown, false)
                    },
            ),
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

// ------------------------------------------------------------------ calls
/// Whether a call is `tostring(todecimal(x))`.
pub(super) open spec fn of_a_decimal(c: Call) -> bool {
    c.name@ == "tostring"@ && c.args@.len() == 1 && match c.args@[0] {
        Argument::Of(a) => match a.says {
            Says::Call(inner) => inner.name@ == "todecimal"@ && own_function(inner) is None,
            _ => false,
        },
        _ => false,
    }
}

/// A number's text without a ".0" at its end.
pub(super) open spec fn without_point_zero(v: Value) -> Value {
    match v {
        Value::Str(s) => if s.len() > 2 && s[s.len() - 2] == '.' && s[s.len() - 1] == '0' {
            Value::Str(s.take(s.len() - 2))
        } else {
            v
        },
        _ => v,
    }
}

/// What the argument with this number comes to: a value's outcomes.
pub(super) open spec fn argument(q: Asked, e: Expr, i: int) -> Comes
    decreases e, 0nat, 0nat,
{
    match e.says {
        Says::Call(c) => if 0 <= i < c.args@.len() {
            match c.args@[i] {
                Argument::Of(a) => value(q, a),
                Argument::Named(_, Some(a), _) => value(q, a),
                _ => anything(),
            }
        } else {
            anything()
        },
        _ => anything(),
    }
}

/// What each argument of a call comes to.
pub(super) open spec fn arguments(q: Asked, e: Expr) -> Seq<Comes>
    decreases e, 0nat, 1nat,
{
    match e.says {
        Says::Call(c) => Seq::new(
            c.args@.len(),
            |i: int|
                if 0 <= i < c.args@.len() {
                    argument(q, e, i)
                } else {
                    anything()
                },
        ),
        _ => Seq::empty(),
    }
}

/// The type of each.
pub(super) open spec fn argument_types(q: Asked, e: Expr) -> Seq<Type>
    decreases e, 0nat, 1nat,
{
    match e.says {
        Says::Call(c) => Seq::new(c.args@.len(), |i: int| argument_type(q, e, i)),
        _ => Seq::empty(),
    }
}

/// Each that the query itself settles.
pub(super) open spec fn constants(q: Asked, c: Call) -> Seq<Option<Value>> {
    Seq::new(c.args@.len(), |i: int| constant_argument(q, c, i))
}

/// Whether the query writes each.
pub(super) open spec fn writtens(q: Asked, c: Call) -> Seq<bool> {
    Seq::new(c.args@.len(), |i: int| written_argument(q, c, i))
}

/// What a call comes to.
pub(super) open spec fn call(q: Asked, e: Expr) -> Comes
    decreases e, 0nat, 3nat,
{
    match e.says {
        Says::Call(c) => match own_function(c) {
            // "Arguments converted to the declared types, bound by number, the
            // body asked of no row."
            Some(f) => match f.body {
                Body::Value(v) => value(
                    Asked { given: bound(q, e, f.takes@.len()), ..outside(q) },
                    v,
                ),
                _ => anything(),
            },
            // "An aggregate … of the rows of its group", in `summarize`.
            None if q.group is Some && tables::grouped::is_aggregate(
                c.name@,
            ) => if q.group->0.free {
                tables::grouped::in_any_turn(q, e)
            } else {
                tables::grouped::aggregate(q, e)
            },
            None if calls::is_window(c.name@) => window(q, e),
            None => {
                let args = arguments(q, e);
                let types = argument_types(q, e);
                let consts = constants(q, c);
                let written = writtens(q, c);
                if !calls::all_values(c.args@) {
                    anything()
                } else if calls::is_parse_json(c.name@) && c.args@.len() == 1 && reread(q, c) {
                    values::either(
                        calls::reparsed(q, parsed_again(q, e)),
                        calls::builtin(q, c.name@, args, types, consts, written, None),
                    )
                } else {
                    let made = calls::builtin(
                        q,
                        c.name@,
                        args,
                        types,
                        consts,
                        written,
                        calls::typed_by(c.args@),
                    );
                    if of_a_decimal(c) {
                        // Known difference (#5624): a `decimal` is a `real`,
                        // which is written with ".0" where KQL writes none.
                        values::either(made, values::mapped(made, |v: Value| without_point_zero(v)))
                    } else {
                        made
                    }
                }
            },
        },
        _ => anything(),
    }
}

/// "Window functions can only be used on serialized sets", which a stage
/// that goes row by row reads in the order its rows come: those rows, and this
/// one's number. Of rows that have no order Kusto refuses the query, so the
/// order they come in may be any.
/// `prev(x, k, d)` is `x` of the row `k` before (1 where it says none), and
/// `d` where there is none, else null; `next` the same after; `row_number()`
/// counts from 1, or from its argument; `row_cumsum(x)` sums `x` of this row
/// and those before, the nulls skipped.
pub(super) open spec fn window(q: Asked, e: Expr) -> Comes
    decreases e, 0nat, 2nat,
{
    match (e.says, q.around) {
        (Says::Call(c), Some((rows, i))) => {
            let name = c.name@;
            let n = c.args@.len();
            let at = |j: int| Asked { row: rows[j], around: Some((rows, j)), ..q };
            if name == "row_number"@ && n == 0 {
                just(Value::Int(i + 1))
            } else if name == "row_number"@ && n == 1 {
                match constant_argument(q, c, 0) {
                    Some(Value::Int(start)) => just(Value::Int(start + i)),
                    _ => values::by_box(q, name, arguments(q, e)),
                }
            } else if (name == "prev"@ || name == "next"@) && 1 <= n <= 3 {
                let k = if n >= 2 {
                    constant_argument(q, c, 1)
                } else {
                    Some(Value::Int(1))
                };
                match (k, c.args@[0]) {
                    (Some(Value::Int(k)), Argument::Of(x)) => {
                        let j = if name == "prev"@ {
                            i - k
                        } else {
                            i + k
                        };
                        if 0 <= j < rows.len() {
                            value(at(j), x)
                        } else if n == 3 {
                            argument(q, e, 2)
                        } else if type_of(q, x) == Type::Str {
                            just(Value::Str(Seq::empty()))
                        } else {
                            just(Value::Missing)
                        }
                    },
                    // Kusto refuses an offset that is no constant.
                    _ => anything(),
                }
            } else if name == "row_cumsum"@ && n == 1 {
                match c.args@[0] {
                    Argument::Of(x) => |f: Fate<Value>|
                        exists|fates: Seq<Fate<Value>>| #[trigger]
                            summed_before(q, e, rows, i, fates, f),
                    _ => anything(),
                }
            } else {
                // `row_cumsum(x, restart)`, `row_rank_*`: KQL's, by the box
                // of its name.
                values::by_box(q, name, arguments(q, e))
            }
        },
        // Outside a stage that goes row by row: KQL's, by the box of its
        // name, where Kusto does not refuse it.
        (Says::Call(c), None) => values::by_box(q, c.name@, arguments(q, e)),
        _ => anything(),
    }
}

/// Whether `fates` are the outcomes of `row_cumsum`'s argument at the rows up
/// to this one, and `f` their sum; the first stop stops it.
pub(super) open spec fn summed_before(
    q: Asked,
    e: Expr,
    rows: Seq<Record>,
    i: int,
    fates: Seq<Fate<Value>>,
    f: Fate<Value>,
) -> bool
    decreases e, 0nat, 1nat,
{
    match e.says {
        Says::Call(c) => 0 < c.args@.len() && match c.args@[0] {
            Argument::Of(x) => {
                &&& 0 <= i < rows.len()
                &&& fates.len() == i + 1
                &&& forall|j: int|
                    0 <= j <= i ==> value(Asked { row: rows[j], around: Some((rows, j)), ..q }, x)(
                        #[trigger] fates[j],
                    )
                &&& match tables::grouped::stop_of(fates) {
                    Some(stop) => f == Err::<Value, Stop>(stop),
                    None => {
                        let present = fates.map_values(|v: Fate<Value>| v->Ok_0).filter(
                            |v: Value| !(v is Missing),
                        );
                        f == Ok::<Value, Stop>(opentide_semantics::aggregate::total(present))
                    },
                }
            },
            _ => false,
        },
        _ => false,
    }
}

/// Whether the one argument of a call is `tostring(x)` of a loose `x`.
pub(super) open spec fn reread(q: Asked, c: Call) -> bool {
    c.args@.len() == 1 && match c.args@[0] {
        Argument::Of(a) => match a.says {
            Says::Call(inner) => inner.name@ == "tostring"@ && own_function(inner) is None
                && inner.args@.len() == 1 && match inner.args@[0] {
                Argument::Of(x) => loose(type_of(q, x)),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// What the `x` of `parse_json(tostring(x))` comes to.
pub(super) open spec fn parsed_again(q: Asked, e: Expr) -> Comes
    decreases e, 0nat, 0nat,
{
    match e.says {
        Says::Call(c) => if 0 < c.args@.len() {
            match c.args@[0] {
                Argument::Of(a) => match a.says {
                    Says::Call(inner) => if 0 < inner.args@.len() {
                        match inner.args@[0] {
                            Argument::Of(x) => value(q, x),
                            _ => anything(),
                        }
                    } else {
                        anything()
                    },
                    _ => anything(),
                },
                _ => anything(),
            }
        } else {
            anything()
        },
        _ => anything(),
    }
}

/// How many of a call's arguments are positional, from the first.
pub(super) open spec fn positional(args: Seq<Argument>, i: nat) -> nat
    decreases args.len() - i,
{
    if i < args.len() && args[i as int] is Of {
        positional(args, i + 1)
    } else {
        i
    }
}

/// Where a call gives the parameter of this name by name, from `i` on.
pub(super) open spec fn named(args: Seq<Argument>, name: Text, i: nat) -> Option<nat>
    decreases args.len() - i,
{
    if i >= args.len() {
        None
    } else if args[i as int] matches Argument::Named(n, Some(_), _) && n@ == name {
        Some(i)
    } else {
        named(args, name, i + 1)
    }
}

/// The first `n` parameters of a call of the query's own function, each with
/// its argument, converted to its declared type.
pub(super) open spec fn bound(q: Asked, e: Expr, n: nat) -> Map<nat, Bound>
    decreases e, 0nat, 2nat, n,
{
    match e.says {
        Says::Call(c) => bound_call(q, c, n, 0),
        _ => q.given,
    }
}

/// The same of a call whose arguments stand `shift` places later than the
/// parameters they are for: `T | invoke f(a)` gives `f` the rows before it
/// first, and `a` second.
pub(super) open spec fn bound_call(q: Asked, c: Call, n: nat, shift: nat) -> Map<nat, Bound>
    decreases c, 1nat, n,
{
    match c.stands {
        Stands::Let(l) => match l.of {
            Of::Function(f) => if shift < n <= f.takes@.len() {
                let p = f.takes@[n - 1];
                let k = (n - 1 - shift) as nat;
                let at = if k < positional(c.args@, 0) {
                    Some(k)
                } else {
                    named(c.args@, p.name@, 0)
                };
                let (may, from, settled) = match at {
                    Some(i) => if i < c.args@.len() {
                        match c.args@[i as int] {
                            Argument::Of(a) => (value(q, a), type_of(q, a), constant(q, a)),
                            Argument::Named(_, Some(a), _) => (
                                value(q, a),
                                type_of(q, a),
                                constant(q, a),
                            ),
                            _ => (anything(), Type::Unknown, None),
                        }
                    } else {
                        (anything(), Type::Unknown, None)
                    },
                    None => match p.default {
                        Some(d) => (
                            value(outside(q), d),
                            type_of(outside(q), d),
                            constant(outside(q), d),
                        ),
                        // Kusto refuses a call without an argument that has
                        // no default.
                        None => (anything(), Type::Unknown, None),
                    },
                };
                let to = match p.ty {
                    Some(ty) => ty,
                    None => from,
                };
                bound_call(q, c, (n - 1) as nat, shift).insert(
                    p.number as nat,
                    if p.is_table {
                        // Rows: those of the table its argument names.
                        Bound::Table(tables::table_argument(q, c, at, p.name@))
                    } else {
                        Bound::Value(
                            values::converted(q, may, from, to),
                            to,
                            // What another type makes of it only its conversion says.
                            if from == to {
                                settled
                            } else {
                                None
                            },
                        )
                    },
                )
            } else {
                q.given
            },
            _ => q.given,
        },
        _ => q.given,
    }
}

} // verus!
