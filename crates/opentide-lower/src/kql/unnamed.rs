//! Columns that an expression does not name (#5243): what is asked of it is the
//! same of two askings that differ in such columns alone.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value, column, one};
use vstd::prelude::*;

use super::meaning::tables::grouped;
use super::meaning::texts::{self, Looked};
use super::meaning::values::{self, Rowed, row_for, test_of};
use crate::told::exact::{May, only};
use opentide_semantics::truth::Truth;
use opentide_semantics::test::said;
use crate::told::outcomes::{Comes, just};
use super::meaning::{
    Asked, adds_whole, argument, argument_type, arguments, call, constants, parsed_again, reread, type_named, writtens, argument_types, call_type, calls, chain, chain_type, constant, constant_argument, declared, found,
    guessed, is_test, kept_as, outside, own_function, plain, read, shaped,
    test, tests, type_of, unsure, unsure_after, value, written_here,
};
use super::tree::{Argument, Call, Expr, Function, Of, Primary, Says, Set, Sign, Stands};
use crate::profile::RowsSay;
use super::types::Type;
use crate::fill::Given;

verus! {

/// Whether every column that `e` may read of the row, at any depth, is in `n`,
/// and it has no `*`.
pub(in crate::kql) open spec fn writes(e: Expr, n: vstd::set::Set<Text>) -> bool
    decreases e,
{
    match e.says {
        Says::Name(m) => n.contains(m.text@),
        Says::All(of) => forall|i: int| 0 <= i < of@.len() ==> writes(#[trigger] of@[i], n),
        Says::Any(of) => forall|i: int| 0 <= i < of@.len() ==> writes(#[trigger] of@[i], n),
        Says::Not(c) => writes_args(c, n),
        Says::Compare(_, l, r) => writes(*l, n) && writes(*r, n),
        Says::Among(_, l, set) => writes(*l, n) && match set {
            Set::Listed(of) => forall|i: int| 0 <= i < of@.len() ==> writes(#[trigger] of@[i], n),
            Set::Table(t) => match (*t.source).is {
                Primary::Named(m) => n.contains(m.text@),
                _ => true,
            },
        },
        Says::Between(_, of, low, high) => writes(*of, n) && writes(*low, n) && writes(*high, n),
        Says::Chain(first, rest) => writes(*first, n) && forall|i: int|
            0 <= i < rest@.len() ==> writes((#[trigger] rest@[i]).1, n),
        Says::Minus(a) => writes(*a, n),
        Says::Plus(a) => writes(*a, n),
        Says::Member(a, _) => writes(*a, n),
        Says::Index(a, at) => writes(*a, n) && writes(*at, n),
        // The two functions that read a column no name says.
        Says::Call(c) => writes_args(c, n) && c.name@ != "column_ifexists"@ && c.name@
            != "columnifexists"@ && c.name@ != "ingestion_time"@,
        Says::Star => false,
        Says::Side(..)
        | Says::Scalar(_)
        | Says::Literal(_)
        | Says::Dynamic(_)
        | Says::Unread(_) => true,
    }
}

/// The same of the values a call is given.
pub(in crate::kql) open spec fn writes_args(c: Call, n: vstd::set::Set<Text>) -> bool
    decreases c,
{
    forall|i: int|
        0 <= i < c.args@.len() ==> match #[trigger] c.args@[i] {
            Argument::Of(a) => writes(a, n),
            Argument::Named(_, Some(a), _) => writes(a, n),
            _ => true,
        }
}

/// Whether two rows have the same under each name of `n`.
pub(in crate::kql) open spec fn rows_alike(
    x: Record,
    y: Record,
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
) -> bool {
    forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> column(Value::Map(x), kept_as(stored, name)) == column(
            Value::Map(y),
            kept_as(stored, name),
        )
}

/// Whether `a` and `b` are the same but for the columns that are not in `n`.
pub(in crate::kql) open spec fn like_for(a: Asked, b: Asked, n: vstd::set::Set<Text>) -> bool {
    &&& a == Asked { row: a.row, columns: a.columns, group: a.group, around: a.around, ..b }
    &&& forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> found(a.columns, name) == found(b.columns, name)
    &&& rows_alike(a.row, b.row, a.stored, n)
    &&& match (a.group, b.group) {
        (Some(x), Some(y)) => x.len() == y.len() && forall|i: int|
            0 <= i < x.len() ==> rows_alike(#[trigger] x[i], y[i], a.stored, n),
        (None, None) => true,
        _ => false,
    }
    &&& match (a.around, b.around) {
        (Some((x, i)), Some((y, j))) => i == j && x.len() == y.len() && forall|k: int|
            0 <= k < x.len() ==> rows_alike(#[trigger] x[k], y[k], a.stored, n),
        (None, None) => true,
        _ => false,
    }
}

proof fn lemma_outside(a: Asked, b: Asked, n: vstd::set::Set<Text>)
    requires
        like_for(a, b, n),
    ensures
        outside(a) == outside(b),
{
}

// ------------------------------------------------------------------ types and constants
proof fn lemma_declared(a: Asked, b: Asked, f: Function, k: nat)
    requires
        a.given == b.given,
    ensures
        declared(a, f, k) == declared(b, f, k),
    decreases k,
{
    if 0 < k <= f.takes@.len() {
        lemma_declared(a, b, f, (k - 1) as nat);
    }
}

/// A value that a call is given names what the call does.
proof fn lemma_given(e: Expr, c: Call, i: int, x: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        e.says == Says::Call(c),
        0 <= i < c.args@.len(),
        c.args@[i] == Argument::Of(x) || (c.args@[i] matches Argument::Named(_, Some(y), _) && y
            == x),
    ensures
        writes(x, n),
{
    reveal_with_fuel(writes_args, 2);
    assert(writes_args(c, n));
    assert(match c.args@[i] {
        Argument::Of(a) => writes(a, n),
        Argument::Named(_, Some(a), _) => writes(a, n),
        _ => true,
    });
}

proof fn lemma_argument_types(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        argument_types(a, e) == argument_types(b, e),
    decreases e, 0nat, 1nat,
{
    if let Says::Call(c) = e.says {
        let x = argument_types(a, e);
        let y = argument_types(b, e);
        assert(x.len() == y.len());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
            lemma_argument_type(a, b, e, i, n);
        }
        assert(x =~= y);
    }
}

/// A function of KQL reads the columns for its type only as `column_ifexists`.
proof fn lemma_call_type(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
        e.says is Call,
    ensures
        call_type(a, e) == call_type(b, e),
    decreases e, 0nat, 2nat,
{
    lemma_outside(a, b, n);
    if let Says::Call(c) = e.says {
        if let Some(f) = own_function(c) {
            lemma_declared(a, b, f, f.takes@.len());
        } else {
            lemma_argument_types(a, b, e, n);
            if c.args@.len() > 0 {
                match c.args@[0] {
                    Argument::Of(x) => {
                        lemma_given(e, c, 0, x, n);
                        lemma_constant(a, b, x, n);
                    },
                    _ => {},
                }
            }
            assert(constant_argument(a, c, 0) == constant_argument(b, c, 0));
            let types = argument_types(a, e);
            let first = if c.args@.len() > 0 {
                constant_argument(a, c, 0)
            } else {
                None
            };
            lemma_builtin_type(
                a.rows,
                c.name@,
                types,
                first,
                calls::typed_by(c.args@),
                a.columns,
                b.columns,
            );
        }
    }
}

proof fn lemma_builtin_type(
    rows: RowsSay,
    name: Text,
    types: Seq<Type>,
    first: Option<Value>,
    typed: Option<Type>,
    x: Seq<(Text, Type)>,
    y: Seq<(Text, Type)>,
)
    requires
        name != "column_ifexists"@,
        name != "columnifexists"@,
    ensures
        calls::builtin_type(rows, name, types, first, typed, x) == calls::builtin_type(
            rows,
            name,
            types,
            first,
            typed,
            y,
        ),
{
}

pub(in crate::kql) proof fn lemma_constant(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        constant(a, e) == constant(b, e),
    decreases e,
{
    lemma_outside(a, b, n);
    match e.says {
        Says::Minus(x) => lemma_constant(a, b, *x, n),
        _ => {},
    }
}

pub(in crate::kql) proof fn lemma_written_here(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        written_here(a, e) == written_here(b, e),
    decreases e,
{
    lemma_outside(a, b, n);
    match e.says {
        Says::Minus(x) => lemma_written_here(a, b, *x, n),
        Says::Plus(x) => lemma_written_here(a, b, *x, n),
        Says::Member(x, _) => lemma_written_here(a, b, *x, n),
        Says::Index(x, _) => lemma_written_here(a, b, *x, n),
        _ => {},
    }
}

pub(in crate::kql) proof fn lemma_type(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        type_of(a, e) == type_of(b, e),
    decreases e, 1nat, 0nat,
{
    lemma_outside(a, b, n);
    match e.says {
        Says::Chain(_, rest) => lemma_chain_type(a, b, e, rest@.len(), n),
        Says::Minus(x) => {
            lemma_type(a, b, *x, n);
            lemma_constant(a, b, *x, n);
        },
        Says::Plus(x) => {
            lemma_type(a, b, *x, n);
            lemma_constant(a, b, *x, n);
        },
        Says::Call(c) => lemma_call_type(a, b, e, n),
        _ => {},
    }
}

proof fn lemma_chain_type(a: Asked, b: Asked, e: Expr, k: nat, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        chain_type(a, e, k) == chain_type(b, e, k),
    decreases e, 0nat, k + 1,
{
    match e.says {
        Says::Chain(first, rest) => if 0 < k <= rest@.len() {
            lemma_chain_type(a, b, e, (k - 1) as nat, n);
            lemma_type(a, b, rest@[k - 1].1, n);
        } else {
            lemma_type(a, b, *first, n);
        },
        _ => {},
    }
}

proof fn lemma_argument_type(a: Asked, b: Asked, e: Expr, i: int, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        argument_type(a, e, i) == argument_type(b, e, i),
    decreases e, 0nat, 0nat,
{
    match e.says {
        Says::Call(c) => if 0 <= i < c.args@.len() {
            match c.args@[i] {
                Argument::Of(x) => {
                    lemma_given(e, c, i, x, n);
                    lemma_type(a, b, x, n);
                },
                _ => {},
            }
        },
        _ => {},
    }
}

pub(in crate::kql) proof fn lemma_unsure(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        unsure(a, e) == unsure(b, e),
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::Minus(x) => lemma_unsure(a, b, *x, n),
        Says::Plus(x) => lemma_unsure(a, b, *x, n),
        Says::Chain(first, rest) => {
            lemma_unsure(a, b, *first, n);
            lemma_unsure_after(a, b, e, rest@.len(), n);
        },
        _ => {},
    }
}

proof fn lemma_unsure_after(a: Asked, b: Asked, e: Expr, k: nat, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        unsure_after(a, e, k) == unsure_after(b, e, k),
    decreases e, 0nat, k,
{
    match e.says {
        Says::Chain(first, rest) => if 0 < k <= rest@.len() {
            lemma_unsure(a, b, rest@[k - 1].1, n);
            lemma_unsure_after(a, b, e, (k - 1) as nat, n);
        },
        _ => {},
    }
}

// ------------------------------------------------------------------ what asks of no row
/// Whether two askings have the same environment, profile and time.
pub(in crate::kql) open spec fn same_world(a: Asked, b: Asked) -> bool {
    &&& a.env == b.env
    &&& a.own == b.own
    &&& a.rows == b.rows
    &&& a.now == b.now
}

/// A row of the profile's own expression gives the same of both: it reads its arguments alone.
pub(in crate::kql) proof fn lemma_expressed(a: Asked, b: Asked, row: Rowed, args: Seq<Comes>)
    requires
        a.env == b.env,
        a.own == b.own,
        a.now == b.now,
    ensures
        values::expressed(a, row, args) == values::expressed(b, row, args),
{
    let x = values::expressed(a, row, args);
    let y = values::expressed(b, row, args);
    assert forall|f: Fate<Value>| #[trigger] x(f) == y(f) by {
        if x(f) {
            lemma_told(a, b, row, args, f);
        }
        if y(f) {
            lemma_told(b, a, row, args, f);
        }
    }
    assert(x =~= y);
}

proof fn lemma_told(a: Asked, b: Asked, row: Rowed, args: Seq<Comes>, f: Fate<Value>)
    requires
        a.env == b.env,
        a.own == b.own,
        a.now == b.now,
        values::expressed(a, row, args)(f),
    ensures
        values::expressed(b, row, args)(f),
{
    let (r, w, at, given, j) = choose|
        r: Record,
        w: World,
        at: Scope,
        given: Seq<Given>,
        j: formal::Json,
    | #[trigger]
        values::filled_at(a, r, row.template->0, row.absent, args, w, at, given, j)
            && values::row_outcome(row.test, w, at, j, f);
    assert(values::filled_at(b, r, row.template->0, row.absent, args, w, at, given, j));
}

proof fn lemma_by_box(a: Asked, b: Asked, name: Text, args: Seq<Comes>)
    requires
        same_world(a, b),
    ensures
        values::by_box(a, name, args) == values::by_box(b, name, args),
{
    assert(values::by_box(a, name, args) =~= values::by_box(b, name, args));
}

proof fn lemma_by_row(a: Asked, b: Asked, kind: Text, name: Text, args: Seq<Comes>)
    requires
        same_world(a, b),
    ensures
        values::by_row(a, kind, name, args) == values::by_row(b, kind, name, args),
{
    lemma_by_box(a, b, name, args);
    if let Some(row) = row_for(a.rows, kind, name, args.len()) {
        lemma_expressed(a, b, row, args);
    }
}

proof fn lemma_converted(a: Asked, b: Asked, v: Comes, from: Type, to: Type)
    requires
        same_world(a, b),
    ensures
        values::converted(a, v, from, to) == values::converted(b, v, from, to),
{
    let name = values::type_name(from) + "::"@ + values::type_name(to);
    let long = values::type_name(Type::Long) + "::"@ + values::type_name(to);
    lemma_by_box(a, b, name, seq![v]);
    lemma_by_box(a, b, "tostring"@, seq![v]);
    lemma_by_row(a, b, "conversion"@, name, seq![v]);
    lemma_by_row(a, b, "conversion"@, long, seq![v]);
}

proof fn lemma_compared(a: Asked, b: Asked, op: Text, x: Comes, tx: Type, y: Comes, ty: Type)
    requires
        same_world(a, b),
    ensures
        values::compared(a, op, x, tx, y, ty) == values::compared(b, op, x, tx, y, ty),
{
    let ha = |u: Value, w: Value| values::related(a, op, one(u), one(w));
    let hb = |u: Value, w: Value| values::related(b, op, one(u), one(w));
    assert forall|u: Value, w: Value| #[trigger] ha(u, w) == hb(u, w) by {
        assert(values::related(a, op, one(u), one(w)) =~= values::related(b, op, one(u), one(w)));
    }
    assert(ha =~= hb);
    lemma_converted(a, b, x, tx, values::met(ty));
    lemma_converted(a, b, y, ty, values::met(tx));
    lemma_converted(a, b, x, Type::Bool, Type::Long);
    lemma_converted(a, b, y, Type::Bool, Type::Long);
    lemma_converted(a, b, y, ty, tx);
    lemma_converted(a, b, x, tx, ty);
    lemma_converted(a, b, y, ty, Type::Long);
    lemma_by_box(a, b, op, seq![x, y]);
    assert(values::brought(a, values::equality(op), x, tx, y, ty) == values::brought(
        b,
        values::equality(op),
        x,
        tx,
        y,
        ty,
    ));
    assert(values::compared(a, op, x, tx, y, ty) =~= values::compared(b, op, x, tx, y, ty));
}

proof fn lemma_compared_to(
    a: Asked,
    b: Asked,
    op: Text,
    x: Comes,
    tx: Type,
    y: Comes,
    ty: Type,
    c: Option<Value>,
)
    requires
        same_world(a, b),
    ensures
        values::compared_to(a, op, x, tx, y, ty, c) == values::compared_to(b, op, x, tx, y, ty, c),
{
    assert forall|p: Comes, tp: Type, r: Comes, tr: Type| #[trigger]
        values::compared(a, op, p, tp, r, tr) == values::compared(b, op, p, tp, r, tr) by {
        lemma_compared(a, b, op, p, tp, r, tr);
    }
    assert(values::typed_constant(a, op, x, tx, y, ty, c) =~= values::typed_constant(
        b,
        op,
        x,
        tx,
        y,
        ty,
        c,
    ));
    assert(values::compared_to(a, op, x, tx, y, ty, c) =~= values::compared_to(
        b,
        op,
        x,
        tx,
        y,
        ty,
        c,
    ));
}

// ------------------------------------------------------------------ operators on texts
proof fn lemma_of_needle(
    a: Asked,
    b: Asked,
    looked: Looked,
    cs: bool,
    written: bool,
    x: Comes,
    y: Comes,
)
    requires
        same_world(a, b),
    ensures
        texts::of_needle(a, looked, cs, written, x, y) == texts::of_needle(
            b,
            looked,
            cs,
            written,
            x,
            y,
        ),
{
    assert forall|s: Text, v: Text| #[trigger]
        texts::cased(a, looked, cs, s, v) == texts::cased(b, looked, cs, s, v) by {
        assert(texts::made_small(a, looked, s, v) =~= texts::made_small(b, looked, s, v));
        assert(texts::cased(a, looked, cs, s, v) =~= texts::cased(b, looked, cs, s, v));
    }
    assert forall|s: Text, v: Text| #[trigger]
        texts::any_folding(a, looked, s, v) == texts::any_folding(b, looked, s, v) by {
        assert(texts::made_small(a, looked, s, v) =~= texts::made_small(b, looked, s, v));
        assert(texts::any_folding(a, looked, s, v) =~= texts::any_folding(b, looked, s, v));
    }
    let f = |u: Value, w: Value| texts::cased(a, looked, cs, texts::text_of(u), texts::text_of(w));
    let g = |u: Value, w: Value| texts::cased(b, looked, cs, texts::text_of(u), texts::text_of(w));
    assert(f =~= g);
    let h = |u: Value, w: Value|
        texts::any_folding(a, looked, texts::text_of(u), texts::text_of(w));
    let k = |u: Value, w: Value|
        texts::any_folding(b, looked, texts::text_of(u), texts::text_of(w));
    assert(h =~= k);
    assert(texts::of_texts(a, looked, cs, x, y) =~= texts::of_texts(b, looked, cs, x, y));
    assert(texts::of_needle(a, looked, cs, written, x, y) =~= texts::of_needle(
        b,
        looked,
        cs,
        written,
        x,
        y,
    ));
}

proof fn lemma_text_test(
    a: Asked,
    b: Asked,
    looked: Looked,
    cs: bool,
    left: Comes,
    tl: Type,
    right: Comes,
    tr: Type,
    needle: Option<Value>,
)
    requires
        same_world(a, b),
    ensures
        texts::text_test(a, looked, cs, left, tl, right, tr, needle) == texts::text_test(
            b,
            looked,
            cs,
            left,
            tl,
            right,
            tr,
            needle,
        ),
{
    lemma_converted(a, b, right, tr, Type::Str);
    lemma_converted(a, b, left, tl, Type::Str);
    assert forall|x: Comes| #[trigger]
        texts::read_loose(a, x, looked, needle) == texts::read_loose(b, x, looked, needle) by {
        lemma_by_row(a, b, "conversion"@, "dynamic::search::other"@, seq![x]);
        lemma_by_row(a, b, "conversion"@, "dynamic::search::each"@, seq![x]);
        lemma_converted(a, b, x, Type::Dyn, Type::Str);
    }
    assert forall|written: bool, x: Comes, y: Comes| #[trigger]
        texts::of_needle(a, looked, cs, written, x, y) == texts::of_needle(
            b,
            looked,
            cs,
            written,
            x,
            y,
        ) by {
        lemma_of_needle(a, b, looked, cs, written, x, y);
    }
    let wanted = values::converted(a, right, tr, Type::Str);
    let f = |x: Value|
        |t: Fate<Truth>|
            {
                let read = texts::of_needle(
                    a,
                    looked,
                    cs,
                    needle is Some,
                    texts::read_loose(a, just(x), looked, needle),
                    wanted,
                );
                if one(x) is Missing && texts::absent_dynamic(looked) is Some {
                    ||| t == Ok::<Truth, Stop>(said(texts::absent_dynamic(looked)->0))
                    ||| cs && needle is None && looked is Word && test_of(
                        wanted,
                        |w: Value| only(said(texts::text_of(w).len() == 0)),
                    )(t)
                    ||| tl == Type::Unknown && texts::of_needle(
                        a,
                        looked,
                        cs,
                        needle is Some,
                        just(Value::Str(Seq::empty())),
                        wanted,
                    )(t)
                } else {
                    read(t)
                }
            };
    let g = |x: Value|
        |t: Fate<Truth>|
            {
                let read = texts::of_needle(
                    b,
                    looked,
                    cs,
                    needle is Some,
                    texts::read_loose(b, just(x), looked, needle),
                    wanted,
                );
                if one(x) is Missing && texts::absent_dynamic(looked) is Some {
                    ||| t == Ok::<Truth, Stop>(said(texts::absent_dynamic(looked)->0))
                    ||| cs && needle is None && looked is Word && test_of(
                        wanted,
                        |w: Value| only(said(texts::text_of(w).len() == 0)),
                    )(t)
                    ||| tl == Type::Unknown && texts::of_needle(
                        b,
                        looked,
                        cs,
                        needle is Some,
                        just(Value::Str(Seq::empty())),
                        wanted,
                    )(t)
                } else {
                    read(t)
                }
            };
    assert forall|x: Value| #[trigger] f(x) == g(x) by {
        assert(f(x) =~= g(x));
    }
    assert(f =~= g);
    assert(texts::text_test(a, looked, cs, left, tl, right, tr, needle) =~= texts::text_test(
        b,
        looked,
        cs,
        left,
        tl,
        right,
        tr,
        needle,
    ));
}

proof fn lemma_on_text(
    a: Asked,
    b: Asked,
    op: Text,
    left: Comes,
    tl: Type,
    right: Comes,
    tr: Type,
    needle: Option<Value>,
)
    requires
        same_world(a, b),
    ensures
        texts::on_text(a, op, left, tl, right, tr, needle) == texts::on_text(
            b,
            op,
            left,
            tl,
            right,
            tr,
            needle,
        ),
{
    if let Some((looked, cs, _)) = texts::text_operator(op) {
        lemma_text_test(a, b, looked, cs, left, tl, right, tr, needle);
    }
}

proof fn lemma_compared_sides(
    a: Asked,
    b: Asked,
    op: Text,
    x: Comes,
    tx: Type,
    cx: Option<Value>,
    y: Comes,
    ty: Type,
    cy: Option<Value>,
)
    requires
        same_world(a, b),
    ensures
        values::compared_sides(a, op, x, tx, cx, y, ty, cy) == values::compared_sides(
            b,
            op,
            x,
            tx,
            cx,
            y,
            ty,
            cy,
        ),
{
    assert forall|p: Comes, tp: Type, r: Comes, tr: Type| #[trigger]
        values::compared(a, op, p, tp, r, tr) == values::compared(b, op, p, tp, r, tr) by {
        lemma_compared(a, b, op, p, tp, r, tr);
    }
    assert(values::compared_sides(a, op, x, tx, cx, y, ty, cy) =~= values::compared_sides(
        b,
        op,
        x,
        tx,
        cx,
        y,
        ty,
        cy,
    ));
}

proof fn lemma_sum(
    a: Asked,
    b: Asked,
    sign: Sign,
    x: Comes,
    tx: Type,
    y: Comes,
    ty: Type,
    divisor: Option<Value>,
)
    requires
        same_world(a, b),
    ensures
        values::sum(a, sign, x, tx, y, ty, divisor) == values::sum(b, sign, x, tx, y, ty, divisor),
{
    assert forall|v: Comes, from: Type, to: Type| #[trigger]
        values::converted(a, v, from, to) == values::converted(b, v, from, to) by {
        lemma_converted(a, b, v, from, to);
    }
    assert forall|kind: Text, name: Text, args: Seq<Comes>| #[trigger]
        values::by_row(a, kind, name, args) == values::by_row(b, kind, name, args) by {
        lemma_by_row(a, b, kind, name, args);
    }
    lemma_by_box(a, b, values::sign_name(sign), seq![x, y]);
    assert(values::by_types(a, sign, x, tx, y, ty, divisor) == values::by_types(
        b,
        sign,
        x,
        tx,
        y,
        ty,
        divisor,
    ));
}

// ------------------------------------------------------------------ values
/// The expressions whose values are said here: no set (`in`). A call is of a function of KQL that reads no other row, and no aggregate.
/// Nor a chain of `+` and `-` alone, whose sum past 64 bits ([`long_sum`]) is not shown to be
/// the same.
pub(in crate::kql) open spec fn valued(e: Expr) -> bool
    decreases e,
{
    match e.says {
        Says::All(of) => forall|i: int| 0 <= i < of@.len() ==> valued(#[trigger] of@[i]),
        Says::Any(of) => forall|i: int| 0 <= i < of@.len() ==> valued(#[trigger] of@[i]),
        Says::Not(c) => c.args@.len() == 1 ==> match c.args@[0] {
            Argument::Of(of) => valued(of),
            _ => true,
        },
        Says::Compare(op, l, r) => !(l.says is Star) && !(r.says is Star) && op@ != "matches regex"@
            && texts::text_operator(op@) is None && valued(*l) && valued(*r),
        Says::Among(..) => false,
        Says::Call(c) => own_function(c) is None && !calls::is_window(c.name@)
            && !grouped::is_aggregate(c.name@) && c.name@ != "ingestion_time"@ && c.name@
            != "column_ifexists"@ && c.name@ != "columnifexists"@ && c.name@ != "datetime_add"@
            && c.name@ != "bin"@ && c.name@ != "floor"@ && valued_args(c),
        Says::Between(_, of, low, high) => valued(*of) && valued(*low) && valued(*high),
        Says::Chain(first, rest) => !adds_whole(e) && valued(*first) && forall|i: int|
            0 <= i < rest@.len() ==> valued((#[trigger] rest@[i]).1),
        Says::Minus(a) => valued(*a),
        Says::Plus(a) => valued(*a),
        Says::Member(a, _) => valued(*a),
        Says::Index(a, at) => valued(*a) && valued(*at),
        _ => true,
    }
}

/// The same of the values a call is given.
pub(in crate::kql) open spec fn valued_args(c: Call) -> bool
    decreases c,
{
    forall|i: int|
        0 <= i < c.args@.len() ==> match #[trigger] c.args@[i] {
            Argument::Of(a) => valued(a),
            Argument::Named(_, Some(a), _) => valued(a),
            _ => true,
        }
}

proof fn lemma_given_valued(e: Expr, c: Call, i: int, x: Expr)
    requires
        valued(e),
        e.says == Says::Call(c),
        0 <= i < c.args@.len(),
        c.args@[i] == Argument::Of(x) || (c.args@[i] matches Argument::Named(_, Some(y), _) && y
            == x),
    ensures
        valued(x),
{
    reveal_with_fuel(valued, 2);
    reveal_with_fuel(valued_args, 2);
    assert(valued(e));
    assert(valued_args(c));
    assert(match c.args@[i] {
        Argument::Of(a) => valued(a),
        Argument::Named(_, Some(a), _) => valued(a),
        _ => true,
    });
}

// ------------------------------------------------------------------ functions of KQL
proof fn lemma_parsed(a: Asked, b: Asked, x: Comes, from: Type, written: bool)
    requires
        same_world(a, b),
    ensures
        calls::reparsed(a, x) == calls::reparsed(b, x),
        calls::parsed(a, x, from, written) == calls::parsed(b, x, from, written),
{
    lemma_by_row(a, b, "conversion"@, "dynamic::reparsed"@, seq![x]);
    lemma_by_row(a, b, "function"@, "parse_json"@, seq![x]);
}

proof fn lemma_to_call(a: Asked, b: Asked, name: Text, x: Comes, from: Type, to: Type)
    requires
        same_world(a, b),
    ensures
        calls::to_call(a, name, x, from, to) == calls::to_call(b, name, x, from, to),
{
    lemma_converted(a, b, x, from, to);
    lemma_converted(a, b, x, from, Type::Str);
    lemma_converted(a, b, x, from, Type::Real);
    lemma_by_row(
        a,
        b,
        "conversion"@,
        "text::decimal"@,
        seq![values::converted(a, x, from, Type::Str), values::converted(a, x, from, Type::Real)],
    );
}

proof fn lemma_null_empty(a: Asked, b: Asked, x: Comes, ty: Type)
    requires
        same_world(a, b),
    ensures
        calls::null_of(a, x, ty) == calls::null_of(b, x, ty),
        calls::empty_of(a, x, ty) == calls::empty_of(b, x, ty),
{
    lemma_by_row(a, b, "conversion"@, calls::null_row(ty), Seq::empty());
    lemma_by_row(a, b, "conversion"@, calls::null_row(ty), seq![x]);
    lemma_by_row(a, b, "conversion"@, calls::empty_row(ty), seq![x]);
}

proof fn lemma_taken(a: Asked, b: Asked, x: Comes, from: Type, to: Type)
    requires
        same_world(a, b),
    ensures
        calls::taken(a, x, from, to) == calls::taken(b, x, from, to),
{
    lemma_converted(a, b, x, from, to);
}

proof fn lemma_case_from(a: Asked, b: Asked, args: Seq<Comes>, types: Seq<Type>, to: Type, i: nat)
    requires
        same_world(a, b),
    ensures
        calls::case_from(a, args, types, to, i) == calls::case_from(b, args, types, to, i),
    decreases args.len() - i,
{
    if i + 2 < args.len() {
        lemma_taken(a, b, args[i + 1int], types[i + 1int], to);
        lemma_converted(a, b, args[i as int], types[i as int], Type::Bool);
        lemma_case_from(a, b, args, types, to, i + 2);
    } else {
        lemma_taken(a, b, args[i as int], types[i as int], to);
    }
    assert(calls::case_from(a, args, types, to, i) =~= calls::case_from(b, args, types, to, i));
}

proof fn lemma_by_its_row(a: Asked, b: Asked, name: Text, args: Seq<Comes>, types: Seq<Type>)
    requires
        same_world(a, b),
    ensures
        calls::by_its_row(a, name, args, types) == calls::by_its_row(b, name, args, types),
{
    lemma_by_box(a, b, name, args);
    assert forall|v: Comes, from: Type, to: Type| #[trigger]
        values::converted(a, v, from, to) == values::converted(b, v, from, to) by {
        lemma_converted(a, b, v, from, to);
    }
    if let Some(of) = row_for(a.rows, "function"@, name, args.len()) {
        let x = Seq::new(
            args.len(),
            |i: int|
                if of.takes.len() == 0 {
                    args[i]
                } else {
                    let want = if i < of.takes.len() {
                        of.takes[i]
                    } else {
                        of.takes.last()
                    };
                    if want == "any"@ {
                        args[i]
                    } else {
                        values::converted(a, args[i], types[i], type_named(want))
                    }
                },
        );
        let y = Seq::new(
            args.len(),
            |i: int|
                if of.takes.len() == 0 {
                    args[i]
                } else {
                    let want = if i < of.takes.len() {
                        of.takes[i]
                    } else {
                        of.takes.last()
                    };
                    if want == "any"@ {
                        args[i]
                    } else {
                        values::converted(b, args[i], types[i], type_named(want))
                    }
                },
        );
        assert(x =~= y);
        lemma_by_row(a, b, "function"@, name, x);
    }
}

proof fn lemma_builtin(
    a: Asked,
    b: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        same_world(a, b),
        name != "column_ifexists"@,
        name != "columnifexists"@,
        name != "datetime_add"@,
        name != "bin"@,
        name != "floor"@,
        name != "ingestion_time"@,
    ensures
        calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ),
{
    let n = args.len();
    let first = if n > 0 {
        consts[0]
    } else {
        None
    };
    lemma_builtin_type(a.rows, name, types, first, typed, a.columns, b.columns);
    let to = calls::builtin_type(a.rows, name, types, first, typed, a.columns);
    assert forall|v: Comes, f: Type, t: Type| #[trigger]
        values::converted(a, v, f, t) == values::converted(b, v, f, t) by {
        lemma_converted(a, b, v, f, t);
    }
    assert forall|x: Seq<Comes>| #[trigger]
        values::by_box(a, name, x) == values::by_box(b, name, x) by {
        lemma_by_box(a, b, name, x);
    }
    assert(values::text_box(a, name, args) == values::text_box(b, name, args));
    lemma_by_row(a, b, "function"@, "bin::other"@, seq![args[0], args[1]]);
    lemma_to_call(a, b, name, args[0], types[0], to);
    lemma_parsed(a, b, args[0], types[0], written[0]);
    lemma_null_empty(a, b, args[0], types[0]);
    lemma_case_from(a, b, args, types, to, 0);
    let ta = Seq::new(n, |i: int| calls::taken(a, args[i], types[i], to));
    let tb = Seq::new(n, |i: int| calls::taken(b, args[i], types[i], to));
    assert forall|i: int| 0 <= i < n implies #[trigger] ta[i] == tb[i] by {
        lemma_taken(a, b, args[i], types[i], to);
    }
    assert(ta =~= tb);
    assert(calls::as_texts(a, args, types, consts) =~= calls::as_texts(b, args, types, consts));
    lemma_by_its_row(a, b, name, args, types);
    lemma_by_its_row(a, b, "round"@, args, types);
    lemma_by_box(a, b, "round"@, args);
    assert(calls::rounded_whole(a, args, types) =~= calls::rounded_whole(b, args, types));
    if calls::conversion_target(name) is Some {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if calls::is_parse_json(name) {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "isnull"@ || name == "isnotnull"@ || name == "notnull"@ || name == "isempty"@ || name
        == "isnotempty"@ || name == "notempty"@ || name == "not"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "iff"@ || name == "iif"@ || name == "case"@ || name == "coalesce"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "strcat"@ || name == "strcat_delim"@ || name == "now"@ || name == "ago"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "toscalar"@ || name == "materialize"@ || name == "substring"@ || name == "split"@
        || name == "replace_string"@ || name == "replace_regex"@ || name == "replace"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "extract"@ || name == "extract_all"@ || name == "extractall"@ || name
        == "extract_json"@ || name == "extractjson"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "trim"@ || name == "trim_start"@ || name == "trim_end"@ || name == "array_slice"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "format_datetime"@ || name == "datetime_diff"@ || name == "datetime_part"@ || name
        == "datepart"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "bag_pack"@ || name == "pack"@ || name == "pack_dictionary"@ || name == "pack_array"@
        || name == "range"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if name == "round"@ {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
    if !(calls::conversion_target(name) is Some) && !(calls::is_parse_json(name)) && !(name
        == "isnull"@ || name == "isnotnull"@ || name == "notnull"@ || name == "isempty"@ || name
        == "isnotempty"@ || name == "notempty"@ || name == "not"@) && !(name == "iff"@ || name
        == "iif"@ || name == "case"@ || name == "coalesce"@) && !(name == "strcat"@ || name
        == "strcat_delim"@ || name == "now"@ || name == "ago"@) && !(name == "bin"@ || name
        == "floor"@) && !(name == "toscalar"@ || name == "materialize"@ || name == "substring"@
        || name == "split"@ || name == "replace_string"@ || name == "replace_regex"@ || name
        == "replace"@) && !(name == "extract"@ || name == "extract_all"@ || name == "extractall"@
        || name == "extract_json"@ || name == "extractjson"@) && !(name == "trim"@ || name
        == "trim_start"@ || name == "trim_end"@ || name == "array_slice"@) && !(name
        == "format_datetime"@ || name == "datetime_diff"@ || name == "datetime_part"@ || name
        == "datepart"@) && !(name == "bag_pack"@ || name == "pack"@ || name == "pack_dictionary"@
        || name == "pack_array"@ || name == "range"@) && !(name == "round"@) {
        assert(calls::builtin(a, name, args, types, consts, written, typed) == calls::builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ));
    }
}

// ------------------------------------------------------------------ calls
proof fn lemma_argument(a: Asked, b: Asked, e: Expr, i: int, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
    ensures
        argument(a, e, i) == argument(b, e, i),
    decreases e, 0nat, 0nat,
{
    if let Says::Call(c) = e.says {
        if 0 <= i < c.args@.len() {
            match c.args@[i] {
                Argument::Of(x) => {
                    lemma_given(e, c, i, x, n);
                    lemma_given_valued(e, c, i, x);
                    lemma_value(a, b, x, n);
                },
                Argument::Named(_, Some(x), _) => {
                    lemma_given(e, c, i, x, n);
                    lemma_given_valued(e, c, i, x);
                    lemma_value(a, b, x, n);
                },
                _ => {},
            }
        }
    }
    assert(argument(a, e, i) =~= argument(b, e, i));
}

proof fn lemma_parsed_again(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
    ensures
        parsed_again(a, e) == parsed_again(b, e),
    decreases e, 0nat, 0nat,
{
    if let Says::Call(c) = e.says {
        if 0 < c.args@.len() {
            if let Argument::Of(y) = c.args@[0] {
                if let Says::Call(inner) = y.says {
                    if 0 < inner.args@.len() {
                        if let Argument::Of(x) = inner.args@[0] {
                            lemma_given(e, c, 0, y, n);
                            lemma_given_valued(e, c, 0, y);
                            lemma_given(y, inner, 0, x, n);
                            lemma_given_valued(y, inner, 0, x);
                            lemma_value(a, b, x, n);
                        }
                    }
                }
            }
        }
    }
    assert(parsed_again(a, e) =~= parsed_again(b, e));
}

proof fn lemma_reread(a: Asked, b: Asked, e: Expr, c: Call, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
        e.says == Says::Call(c),
    ensures
        reread(a, c) == reread(b, c),
{
    if c.args@.len() == 1 {
        if let Argument::Of(y) = c.args@[0] {
            if let Says::Call(inner) = y.says {
                if inner.args@.len() == 1 {
                    if let Argument::Of(x) = inner.args@[0] {
                        lemma_given(e, c, 0, y, n);
                        lemma_given(y, inner, 0, x, n);
                        lemma_type(a, b, x, n);
                    }
                }
            }
        }
    }
}

proof fn lemma_call(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
        e.says is Call,
    ensures
        call(a, e) == call(b, e),
    decreases e, 0nat, 3nat,
{
    if let Says::Call(c) = e.says {
        reveal_with_fuel(writes, 2);
        reveal_with_fuel(valued, 2);
        assert(writes(e, n));
        assert(valued(e));
        let x = arguments(a, e);
        let y = arguments(b, e);
        assert(x.len() == y.len());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
            lemma_argument(a, b, e, i, n);
        }
        assert(x =~= y);
        lemma_argument_types(a, b, e, n);
        let p = constants(a, c);
        let q = constants(b, c);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == q[i] by {
            if let Argument::Of(z) = c.args@[i] {
                lemma_given(e, c, i, z, n);
                lemma_constant(a, b, z, n);
            }
        }
        assert(p =~= q);
        let v = writtens(a, c);
        let w = writtens(b, c);
        assert forall|i: int| 0 <= i < v.len() implies #[trigger] v[i] == w[i] by {
            if let Argument::Of(z) = c.args@[i] {
                lemma_given(e, c, i, z, n);
                lemma_written_here(a, b, z, n);
            }
        }
        assert(v =~= w);
        lemma_reread(a, b, e, c, n);
        lemma_parsed_again(a, b, e, n);
        lemma_parsed(a, b, parsed_again(a, e), Type::Unknown, false);
        let types = argument_types(a, e);
        lemma_builtin(a, b, c.name@, x, types, p, v, None);
        lemma_builtin(a, b, c.name@, x, types, p, v, calls::typed_by(c.args@));
    }
    assert(call(a, e) =~= call(b, e));
}

proof fn lemma_read(a: Asked, b: Asked, name: Text, ty: Type)
    requires
        column(Value::Map(a.row), kept_as(a.stored, name)) == column(
            Value::Map(b.row),
            kept_as(b.stored, name),
        ),
    ensures
        read(a, name, ty) == read(b, name, ty),
{
    assert(read(a, name, ty) =~= read(b, name, ty));
}

pub(in crate::kql) proof fn lemma_value(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
    ensures
        value(a, e) == value(b, e),
    decreases e, 2nat, 0nat,
{
    if is_test(e) {
        lemma_shaped(a, b, e, n);
    } else {
        lemma_plain(a, b, e, n);
    }
    assert(value(a, e) =~= value(b, e));
}

pub(in crate::kql) proof fn lemma_test(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
    ensures
        test(a, e) == test(b, e),
    decreases e, 2nat, 0nat,
{
    if is_test(e) {
        lemma_shaped(a, b, e, n);
    } else {
        lemma_plain(a, b, e, n);
        lemma_type(a, b, e, n);
        lemma_converted(a, b, plain(a, e), type_of(a, e), Type::Bool);
    }
    assert(test(a, e) =~= test(b, e));
}

proof fn lemma_connected(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
        e.says is All,
    ensures
        shaped(a, e) == shaped(b, e),
    decreases e, 0nat, 7nat,
{
    reveal_with_fuel(writes, 2);
    reveal_with_fuel(valued, 2);
    assert(writes(e, n));
    assert(valued(e));
    if let Says::All(of) = e.says {
        let x = tests(a, e);
        let y = tests(b, e);
        assert(x.len() == y.len());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
            assert(writes(of@[i], n));
            assert(valued(of@[i]));
            lemma_test(a, b, of@[i], n);
        }
        assert(x =~= y);
    }
    assert(shaped(a, e) =~= shaped(b, e));
}

proof fn lemma_alternatives(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
        e.says is Any,
    ensures
        shaped(a, e) == shaped(b, e),
    decreases e, 0nat, 7nat,
{
    reveal_with_fuel(writes, 2);
    reveal_with_fuel(valued, 2);
    assert(writes(e, n));
    assert(valued(e));
    if let Says::Any(of) = e.says {
        let x = tests(a, e);
        let y = tests(b, e);
        assert(x.len() == y.len());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
            assert(writes(of@[i], n));
            assert(valued(of@[i]));
            lemma_test(a, b, of@[i], n);
        }
        assert(x =~= y);
    }
    assert(shaped(a, e) =~= shaped(b, e));
}

proof fn lemma_negation(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
        e.says is Not,
    ensures
        shaped(a, e) == shaped(b, e),
    decreases e, 0nat, 7nat,
{
    if let Says::Not(c) = e.says {
        if c.args@.len() == 1 {
            match c.args@[0] {
                Argument::Of(of) => {
                    reveal_with_fuel(writes_args, 2);
                    assert(writes_args(c, n));
                    assert(match c.args@[0] {
                        Argument::Of(v) => writes(v, n),
                        _ => true,
                    });
                    lemma_test(a, b, of, n);
                },
                _ => {},
            }
        }
    }
    assert(shaped(a, e) =~= shaped(b, e));
}

proof fn lemma_comparison(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
        e.says is Compare,
    ensures
        shaped(a, e) == shaped(b, e),
    decreases e, 0nat, 7nat,
{
    if let Says::Compare(op, l, r) = e.says {
        lemma_value(a, b, *l, n);
        lemma_value(a, b, *r, n);
        lemma_type(a, b, *l, n);
        lemma_type(a, b, *r, n);
        lemma_constant(a, b, *l, n);
        lemma_constant(a, b, *r, n);
        lemma_unsure(a, b, *l, n);
        lemma_compared_sides(
            a,
            b,
            op@,
            value(a, *l),
            type_of(a, *l),
            constant(a, *l),
            value(a, *r),
            type_of(a, *r),
            constant(a, *r),
        );
        lemma_compared(a, b, op@, value(a, *l), Type::Unknown, value(a, *r), type_of(a, *r));
    }
    assert(shaped(a, e) =~= shaped(b, e));
}

proof fn lemma_range(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
        e.says is Between,
    ensures
        shaped(a, e) == shaped(b, e),
    decreases e, 0nat, 7nat,
{
    if let Says::Between(_, of, low, high) = e.says {
        lemma_value(a, b, *of, n);
        lemma_value(a, b, *low, n);
        lemma_value(a, b, *high, n);
        lemma_type(a, b, *of, n);
        lemma_type(a, b, *low, n);
        lemma_type(a, b, *high, n);
        lemma_constant(a, b, *of, n);
        lemma_constant(a, b, *low, n);
        lemma_constant(a, b, *high, n);
        let (x, tx, cx) = (value(a, *of), type_of(a, *of), constant(a, *of));
        let (lo, tlo) = (value(a, *low), type_of(a, *low));
        lemma_sum(a, b, Sign::Plus, lo, tlo, value(a, *high), Type::Span, None);
        lemma_compared_sides(a, b, ">="@, x, tx, cx, lo, tlo, constant(a, *low));
        let hi = values::sum(a, Sign::Plus, lo, tlo, value(a, *high), Type::Span, None);
        lemma_compared_sides(a, b, "<="@, x, tx, cx, hi, Type::Time, None);
        lemma_compared_sides(
            a,
            b,
            "<="@,
            x,
            tx,
            cx,
            value(a, *high),
            type_of(a, *high),
            constant(a, *high),
        );
    }
    assert(shaped(a, e) =~= shaped(b, e));
}

proof fn lemma_shaped(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        is_test(e),
        like_for(a, b, n),
    ensures
        shaped(a, e) == shaped(b, e),
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::All(_) => lemma_connected(a, b, e, n),
        Says::Any(_) => lemma_alternatives(a, b, e, n),
        Says::Not(_) => lemma_negation(a, b, e, n),
        Says::Compare(..) => lemma_comparison(a, b, e, n),
        Says::Between(..) => lemma_range(a, b, e, n),
        _ => {},
    }
}

proof fn lemma_plain(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        !is_test(e),
        like_for(a, b, n),
    ensures
        plain(a, e) == plain(b, e),
    decreases e, 1nat, 0nat,
{
    lemma_outside(a, b, n);
    match e.says {
        Says::Chain(first, rest) => {
            lemma_chain(a, b, e, rest@.len(), n);
        },
        Says::Minus(x) => {
            lemma_value(a, b, *x, n);
            lemma_type(a, b, *x, n);
        },
        Says::Plus(x) => lemma_value(a, b, *x, n),
        Says::Member(x, _) => {
            lemma_value(a, b, *x, n);
            lemma_type(a, b, *x, n);
            lemma_written_here(a, b, *x, n);
        },
        Says::Side(left, name) => if a.sides.dom().contains(left) {
            let side = a.sides[left];
            let at_a = Asked {
                row: side.row,
                columns: side.columns,
                open: side.open,
                stored: side.stored,
                ..a
            };
            let at_b = Asked {
                row: side.row,
                columns: side.columns,
                open: side.open,
                stored: side.stored,
                ..b
            };
            lemma_read(at_a, at_b, name@, Type::Unknown);
            if let Some(ty) = found(side.columns, name@) {
                lemma_read(at_a, at_b, name@, ty);
            }
        },
        Says::Index(x, at) => {
            lemma_value(a, b, *x, n);
            lemma_value(a, b, *at, n);
            lemma_type(a, b, *x, n);
            lemma_type(a, b, *at, n);
            lemma_written_here(a, b, *x, n);
            lemma_by_box(a, b, "[]"@, seq![value(a, *x), value(a, *at)]);
        },
        Says::Name(m) => {
            assert(n.contains(m.text@));
            lemma_by_box(a, b, m.text@, Seq::empty());
            lemma_read(a, b, m.text@, Type::Unknown);
            if let Some(ty) = found(a.columns, m.text@) {
                lemma_read(a, b, m.text@, ty);
            }
        },
        Says::Literal(literal) => lemma_by_box(
            a,
            b,
            "literal"@,
            seq![just(Value::Str(literal.strings@))],
        ),
        Says::Dynamic(_) => lemma_by_box(a, b, "dynamic"@, Seq::empty()),
        Says::Unread(name) => lemma_by_box(a, b, name@, Seq::empty()),
        Says::Call(_) => lemma_call(a, b, e, n),
        _ => {},
    }
    assert(plain(a, e) =~= plain(b, e));
}

proof fn lemma_chain(a: Asked, b: Asked, e: Expr, k: nat, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        valued(e),
        like_for(a, b, n),
    ensures
        chain(a, e, k) == chain(b, e, k),
    decreases e, 0nat, k + 2,
{
    match e.says {
        Says::Chain(first, rest) => if 0 < k <= rest@.len() {
            let x = rest@[k - 1].1;
            assert(writes(x, n));
            assert(valued(x));
            lemma_chain(a, b, e, (k - 1) as nat, n);
            lemma_chain_type(a, b, e, (k - 1) as nat, n);
            lemma_value(a, b, x, n);
            lemma_type(a, b, x, n);
            lemma_constant(a, b, x, n);
            lemma_sum(
                a,
                b,
                rest@[k - 1].0,
                chain(a, e, (k - 1) as nat),
                chain_type(a, e, (k - 1) as nat),
                value(a, x),
                type_of(a, x),
                constant(a, x),
            );
        } else {
            lemma_value(a, b, *first, n);
        },
        _ => {},
    }
    assert(chain(a, e, k) =~= chain(b, e, k));
}

} // verus!
