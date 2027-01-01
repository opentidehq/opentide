//! What an expression means does not depend on a cell of the row that no expression can name
//! (#5243). The lowering puts such cells in for a while (`window::1` for `prev(x)`, `order::1`
//! for a sort), and the theorem takes them away again.
//!
//! The rows of the profile are asked at the row, through terms that may read any cell of it, so
//! that they give the same at both rows is a premise ([`blind`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Text, Value, column};
use vstd::prelude::*;

use crate::told::exact::{May, any_of};
use crate::told::outcomes::Comes;

use super::chosen_values::{types_said, values_said};
use super::frame::{covered, covers_own, entered, inside, values_of};
use super::meaning::calls::{self, builtin};
use super::meaning::texts::{self, Looked, Member, Members};
use super::meaning::values::{self, Rowed, by_row, converted, expressed, filled, row_outcome};
use super::meaning::{self, Asked, found, is_test, kept_as, type_of};
use super::starred::{is_told_row, of_plain};
use super::tree::{Argument, Expr, Function, Says};
use super::calls::Known;
use super::chosen_values::{choice_named, fits_choice, is_chosen, picked, settles_no_loose};
use super::frame::{asks_type, set_texts, writes_text};
use super::told_times::{is_known, timed_by};
use super::reparsed::is_reading;
use super::tree::{Call, Set};
use super::worded::{constants_said, fits_word, is_worded, lemma_is_worded, texts_said, word_named};
use super::wording::Wording;
use super::compared::no_list;
use super::frame::{holds, among_rows, finds_texts, compares, has_default, matches_pattern, parts_of, searches, searches_row, takes, text_said, types_of};
use super::tree::{Body, Of, Sign, Stands};
use super::types::Type;

// Writes out the letters of some texts, which tells them apart.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Two askings that differ in the row alone.
pub(in crate::kql) open spec fn alike(a: Asked, b: Asked) -> bool {
    b == (Asked { row: b.row, ..a })
}

/// Whether the two rows hold the same in every column that has a name.
pub(in crate::kql) open spec fn same_cells(a: Asked, b: Asked) -> bool {
    forall|name: Text|
        found(a.columns, name) is Some ==> #[trigger] column(
            Value::Map(a.row),
            kept_as(a.stored, name),
        ) == column(Value::Map(b.row), kept_as(a.stored, name))
}

/// Whether the rows of the profile give the same at both rows.
pub(in crate::kql) open spec fn blind(a: Asked, b: Asked) -> bool {
    forall|kind: Text, name: Text, args: Seq<Comes>| #[trigger]
        by_row(a, kind, name, args) == by_row(b, kind, name, args)
}

/// Whether `b` is `a` but for cells that no expression names.
pub(in crate::kql) open spec fn hides(a: Asked, b: Asked) -> bool {
    alike(a, b) && same_cells(a, b) && blind(a, b)
}

// ------------------------------------------------------------------ the rows of the profile
/// A row's expression reads of an asking its environment and its row alone.
proof fn lemma_expressed_here(a: Asked, x: Asked, row: Rowed, args: Seq<Comes>, f: Fate<Value>)
    requires
        x.env == a.env,
        x.own == a.own,
        x.now == a.now,
        x.events == a.events,
        x.row == a.row,
        expressed(a, row, args)(f),
    ensures
        expressed(x, row, args)(f),
{
    let (w, at, given, j) = choose|
        w: opentide_semantics::meaning::World,
        at: opentide_semantics::env::Scope,
        given: Seq<crate::fill::Given>,
        j: opentide_semantics::json::Json,
    | #[trigger]
        filled(a, row.template->0, row.absent, args, w, at, given, j) && row_outcome(
            row.test,
            w,
            at,
            j,
            f,
        );
    assert(filled(x, row.template->0, row.absent, args, w, at, given, j));
}

/// The same of an entry of the profile.
proof fn lemma_row_here(a: Asked, x: Asked, kind: Text, name: Text, args: Seq<Comes>)
    requires
        x.env == a.env,
        x.own == a.own,
        x.now == a.now,
        x.events == a.events,
        x.rows == a.rows,
        x.row == a.row,
    ensures
        by_row(a, kind, name, args) == by_row(x, kind, name, args),
{
    if let Some(row) = values::row_for(a.rows, kind, name, args.len()) {
        if row.template is Some {
            assert forall|f: Fate<Value>| #![trigger expressed(a, row, args)(f)] expressed(a, row, args)(f) == expressed(x, row, args)(
                f,
            ) by {
                if expressed(a, row, args)(f) {
                    lemma_expressed_here(a, x, row, args, f);
                }
                if expressed(x, row, args)(f) {
                    lemma_expressed_here(x, a, row, args, f);
                }
            }
            assert(expressed(a, row, args) =~= expressed(x, row, args));
        }
    }
}

proof fn lemma_blind_here(a: Asked, b: Asked, x: Asked, y: Asked)
    requires
        blind(a, b),
        x.env == a.env && x.own == a.own && x.now == a.now && x.events == a.events,
        x.rows == a.rows && x.row == a.row,
        y.env == b.env && y.own == b.own && y.now == b.now && y.events == b.events,
        y.rows == b.rows && y.row == b.row,
    ensures
        blind(x, y),
{
    assert forall|kind: Text, name: Text, args: Seq<Comes>| #[trigger]
        by_row(x, kind, name, args) == by_row(y, kind, name, args) by {
        lemma_row_here(a, x, kind, name, args);
        lemma_row_here(b, y, kind, name, args);
        assert(by_row(a, kind, name, args) == by_row(b, kind, name, args));
    }
}

// ------------------------------------------------------------------ conversions and comparisons
proof fn lemma_converted(a: Asked, b: Asked, v: Comes, from: Type, to: Type)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        converted(a, v, from, to) == converted(b, v, from, to),
{
}

proof fn lemma_converted_all(a: Asked, b: Asked)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        forall|v: Comes, from: Type, to: Type| #[trigger]
            converted(a, v, from, to) == converted(b, v, from, to),
{
    assert forall|v: Comes, from: Type, to: Type| #[trigger]
        converted(a, v, from, to) == converted(b, v, from, to) by {
        lemma_converted(a, b, v, from, to);
    }
}

proof fn lemma_related(a: Asked, b: Asked, op: Text)
    requires
        alike(a, b),
    ensures
        forall|x: Value, y: Value| #[trigger]
            values::related(a, op, x, y) == values::related(b, op, x, y),
{
    assert forall|x: Value, y: Value| #[trigger]
        values::related(a, op, x, y) == values::related(b, op, x, y) by {
        assert(values::related(a, op, x, y) =~= values::related(b, op, x, y));
    }
}

proof fn lemma_compared(a: Asked, b: Asked, op: Text, x: Comes, tx: Type, y: Comes, ty: Type)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        values::compared(a, op, x, tx, y, ty) == values::compared(b, op, x, tx, y, ty),
{
    lemma_converted_all(a, b);
    lemma_related(a, b, op);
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

proof fn lemma_compared_all(a: Asked, b: Asked)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        forall|op: Text, x: Comes, tx: Type, y: Comes, ty: Type| #[trigger]
            values::compared(a, op, x, tx, y, ty) == values::compared(b, op, x, tx, y, ty),
{
    assert forall|op: Text, x: Comes, tx: Type, y: Comes, ty: Type| #[trigger]
        values::compared(a, op, x, tx, y, ty) == values::compared(b, op, x, tx, y, ty) by {
        lemma_compared(a, b, op, x, tx, y, ty);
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
        alike(a, b),
        blind(a, b),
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
    lemma_compared_all(a, b);
    assert(values::compared_to(a, op, x, tx, y, ty, cy) =~= values::compared_to(
        b,
        op,
        x,
        tx,
        y,
        ty,
        cy,
    ));
    assert(values::ordered_constant(a, op, x, tx, y, ty, cy) =~= values::ordered_constant(
        b,
        op,
        x,
        tx,
        y,
        ty,
        cy,
    ));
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
    sign: super::tree::Sign,
    x: Comes,
    tx: Type,
    y: Comes,
    ty: Type,
    d: Option<Value>,
)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        values::sum(a, sign, x, tx, y, ty, d) == values::sum(b, sign, x, tx, y, ty, d),
{
    lemma_converted_all(a, b);
    assert(values::by_types(a, sign, x, tx, y, ty, d) == values::by_types(
        b,
        sign,
        x,
        tx,
        y,
        ty,
        d,
    ));
}

// ------------------------------------------------------------------ tests of texts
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
        alike(a, b),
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

proof fn lemma_read_loose(a: Asked, b: Asked, x: Comes, looked: Looked, needle: Option<Value>)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        texts::read_loose(a, x, looked, needle) == texts::read_loose(b, x, looked, needle),
{
    lemma_converted_all(a, b);
}

proof fn lemma_text_test(
    a: Asked,
    b: Asked,
    looked: Looked,
    cs: bool,
    x: Comes,
    tx: Type,
    y: Comes,
    ty: Type,
    needle: Option<Value>,
)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        texts::text_test(a, looked, cs, x, tx, y, ty, needle) == texts::text_test(
            b,
            looked,
            cs,
            x,
            tx,
            y,
            ty,
            needle,
        ),
{
    lemma_converted_all(a, b);
    assert forall|v: Comes, w: Comes, written: bool| #[trigger]
        texts::of_needle(a, looked, cs, written, v, w) == texts::of_needle(
            b,
            looked,
            cs,
            written,
            v,
            w,
        ) by {
        lemma_of_needle(a, b, looked, cs, written, v, w);
    }
    assert forall|v: Comes| #[trigger]
        texts::read_loose(a, v, looked, needle) == texts::read_loose(b, v, looked, needle) by {
        lemma_read_loose(a, b, v, looked, needle);
    }
    assert(texts::text_test(a, looked, cs, x, tx, y, ty, needle) =~= texts::text_test(
        b,
        looked,
        cs,
        x,
        tx,
        y,
        ty,
        needle,
    ));
}

proof fn lemma_on_text(a: Asked, b: Asked)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        forall|op: Text, x: Comes, tx: Type, y: Comes, ty: Type, needle: Option<Value>| #[trigger]
            texts::on_text(a, op, x, tx, y, ty, needle) == texts::on_text(
                b,
                op,
                x,
                tx,
                y,
                ty,
                needle,
            ),
{
    assert forall|op: Text, x: Comes, tx: Type, y: Comes, ty: Type, needle: Option<Value>|
        #[trigger] texts::on_text(a, op, x, tx, y, ty, needle) == texts::on_text(
            b,
            op,
            x,
            tx,
            y,
            ty,
            needle,
        ) by {
        if let Some((looked, cs, negated)) = texts::text_operator(op) {
            lemma_text_test(a, b, looked, cs, x, tx, y, ty, needle);
        }
    }
}

proof fn lemma_matches_regex(a: Asked, b: Asked, x: Comes, tx: Type, pattern: Option<Value>)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        texts::matches_regex(a, x, tx, pattern) == texts::matches_regex(b, x, tx, pattern),
{
    lemma_converted_all(a, b);
}

// ------------------------------------------------------------------ sets
proof fn lemma_equals_member(
    a: Asked,
    b: Asked,
    x: Comes,
    tx: Type,
    cx: Option<Value>,
    m: Member,
)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        texts::equals_member(a, x, tx, cx, m) == texts::equals_member(b, x, tx, cx, m),
{
    lemma_converted_all(a, b);
    lemma_compared_all(a, b);
    assert forall|op: Text, y: Comes, ty: Type, c: Option<Value>| #[trigger]
        values::compared_to(a, op, x, tx, y, ty, c) == values::compared_to(
            b,
            op,
            x,
            tx,
            y,
            ty,
            c,
        ) by {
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
    assert(texts::equals_member(a, x, tx, cx, m) =~= texts::equals_member(b, x, tx, cx, m));
}

proof fn lemma_one_member(a: Asked, b: Asked, x: Comes, tx: Type, cx: Option<Value>, m: Member)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        texts::equals_member(a, x, tx, cx, m) == texts::equals_member(b, x, tx, cx, m),
        texts::folded_member(a, x, tx, cx, m) == texts::folded_member(b, x, tx, cx, m),
        texts::has_member(a, x, tx, m) == texts::has_member(b, x, tx, m),
{
    lemma_equals_member(a, b, x, tx, cx, m);
    lemma_on_text(a, b);
    assert(texts::folded_member(a, x, tx, cx, m) =~= texts::folded_member(b, x, tx, cx, m));
}

proof fn lemma_among(
    a: Asked,
    b: Asked,
    op: Text,
    x: Comes,
    tx: Type,
    cx: Option<Value>,
    members: Members,
)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        texts::among(a, op, x, tx, cx, members) == texts::among(b, op, x, tx, cx, members),
{
    assert forall|m: Member| #[trigger]
        texts::equals_member(a, x, tx, cx, m) == texts::equals_member(b, x, tx, cx, m) by {
        lemma_one_member(a, b, x, tx, cx, m);
    }
    assert forall|m: Member| #[trigger]
        texts::folded_member(a, x, tx, cx, m) == texts::folded_member(b, x, tx, cx, m) by {
        lemma_one_member(a, b, x, tx, cx, m);
    }
    assert forall|m: Member| #[trigger]
        texts::has_member(a, x, tx, m) == texts::has_member(b, x, tx, m) by {
        lemma_one_member(a, b, x, tx, cx, m);
    }
    let equal_a = |list: Seq<Member>| any_of(list.map_values(|m: Member| texts::equals_member(a, x, tx, cx, m)));
    let equal_b = |list: Seq<Member>| any_of(list.map_values(|m: Member| texts::equals_member(b, x, tx, cx, m)));
    assert forall|list: Seq<Member>| #[trigger] equal_a(list) == equal_b(list) by {
        assert(list.map_values(|m: Member| texts::equals_member(a, x, tx, cx, m)) =~= list.map_values(|m: Member| texts::equals_member(b, x, tx, cx, m)));
    }
    assert(equal_a =~= equal_b);
    let folded_a = |list: Seq<Member>| any_of(list.map_values(|m: Member| texts::folded_member(a, x, tx, cx, m)));
    let folded_b = |list: Seq<Member>| any_of(list.map_values(|m: Member| texts::folded_member(b, x, tx, cx, m)));
    assert forall|list: Seq<Member>| #[trigger] folded_a(list) == folded_b(list) by {
        assert(list.map_values(|m: Member| texts::folded_member(a, x, tx, cx, m)) =~= list.map_values(|m: Member| texts::folded_member(b, x, tx, cx, m)));
    }
    assert(folded_a =~= folded_b);
    let has_a = |list: Seq<Member>| list.map_values(|m: Member| texts::has_member(a, x, tx, m));
    let has_b = |list: Seq<Member>| list.map_values(|m: Member| texts::has_member(b, x, tx, m));
    assert forall|list: Seq<Member>| #[trigger] has_a(list) == has_b(list) by {
        assert(list.map_values(|m: Member| texts::has_member(a, x, tx, m)) =~= list.map_values(|m: Member| texts::has_member(b, x, tx, m)));
    }
    assert(has_a =~= has_b);
    assert(texts::set_box(a, op, x, tx, members) =~= texts::set_box(b, op, x, tx, members));
    assert(texts::among(a, op, x, tx, cx, members) =~= texts::among(b, op, x, tx, cx, members));
}

// ------------------------------------------------------------------ `*`
proof fn lemma_read(a: Asked, b: Asked, name: Text, ty: Type)
    requires
        alike(a, b),
        same_cells(a, b),
        found(a.columns, name) is Some,
    ensures
        meaning::read(a, name, ty) == meaning::read(b, name, ty),
{
    assert(column(Value::Map(a.row), kept_as(a.stored, name)) == column(
        Value::Map(b.row),
        kept_as(b.stored, name),
    ));
    assert(meaning::read(a, name, ty) =~= meaning::read(b, name, ty));
}

proof fn lemma_column_found(columns: Seq<(Text, Type)>, i: int)
    requires
        0 <= i < columns.len(),
    ensures
        found(columns, columns[i].0) is Some,
    decreases i,
{
    if i > 0 {
        assert(columns.drop_first()[i - 1] == columns[i]);
        lemma_column_found(columns.drop_first(), i - 1);
    }
}

proof fn lemma_star_column(
    a: Asked,
    b: Asked,
    looked: Looked,
    cs: bool,
    name: Text,
    ty: Type,
    y: Comes,
    tr: Type,
    needle: Option<Value>,
)
    requires
        hides(a, b),
        found(a.columns, name) is Some,
    ensures
        texts::star_column(a, looked, cs, name, ty, y, tr, needle) == texts::star_column(
            b,
            looked,
            cs,
            name,
            ty,
            y,
            tr,
            needle,
        ),
{
    lemma_read(a, b, name, ty);
    if ty == Type::Str || super::meaning::loose(ty) {
        lemma_text_test(a, b, looked, cs, meaning::read(a, name, ty), ty, y, tr, needle);
    }
}

proof fn lemma_star(a: Asked, b: Asked, op: Text, y: Comes, tr: Type, needle: Option<Value>)
    requires
        hides(a, b),
    ensures
        texts::star(a, op, y, tr, needle) == texts::star(b, op, y, tr, needle),
{
    assert forall|looked: Looked, cs: bool|
        #![trigger texts::star_column(a, looked, cs, op, tr, y, tr, needle)]
        a.columns.map_values(
            |c: (Text, Type)| texts::star_column(a, looked, cs, c.0, c.1, y, tr, needle),
        ) =~= b.columns.map_values(
            |c: (Text, Type)| texts::star_column(b, looked, cs, c.0, c.1, y, tr, needle),
        ) by {
        assert forall|i: int| 0 <= i < a.columns.len() implies texts::star_column(
            a,
            looked,
            cs,
            (#[trigger] a.columns[i]).0,
            a.columns[i].1,
            y,
            tr,
            needle,
        ) == texts::star_column(b, looked, cs, a.columns[i].0, a.columns[i].1, y, tr, needle) by {
            lemma_column_found(a.columns, i);
            lemma_star_column(
                a,
                b,
                looked,
                cs,
                a.columns[i].0,
                a.columns[i].1,
                y,
                tr,
                needle,
            );
        }
    }
    let how = if op == "=="@ {
        Some((Looked::Equal, true, false))
    } else if op == "!="@ {
        Some((Looked::Equal, true, true))
    } else {
        texts::text_operator(op)
    };
    if let Some((looked, cs, negated)) = how {
        let _ = texts::star_column(a, looked, cs, op, tr, y, tr, needle);
    }
    assert(texts::star(a, op, y, tr, needle) =~= texts::star(b, op, y, tr, needle));
}

// ------------------------------------------------------------------ the functions
/// The conversions and tests that a function is made of.
proof fn lemma_parts_of_calls(a: Asked, b: Asked)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        forall|name: Text, x: Comes, from: Type, to: Type| #[trigger]
            calls::to_call(a, name, x, from, to) == calls::to_call(b, name, x, from, to),
        forall|x: Comes, from: Type, written: bool| #[trigger]
            calls::parsed(a, x, from, written) == calls::parsed(b, x, from, written),
        forall|x: Comes| #[trigger] calls::reparsed(a, x) == calls::reparsed(b, x),
        forall|x: Comes, ty: Type| #[trigger]
            calls::null_of(a, x, ty) == calls::null_of(b, x, ty),
        forall|x: Comes, ty: Type| #[trigger]
            calls::empty_of(a, x, ty) == calls::empty_of(b, x, ty),
        forall|x: Comes, from: Type, to: Type| #[trigger]
            calls::taken(a, x, from, to) == calls::taken(b, x, from, to),
{
    lemma_converted_all(a, b);
    assert forall|x: Comes| #[trigger] calls::reparsed(a, x) == calls::reparsed(b, x) by {}
    assert forall|x: Comes, from: Type, written: bool| #[trigger]
        calls::parsed(a, x, from, written) == calls::parsed(b, x, from, written) by {
        assert(calls::reparsed(a, x) == calls::reparsed(b, x));
    }
}

proof fn lemma_case_from(
    a: Asked,
    b: Asked,
    args: Seq<Comes>,
    types: Seq<Type>,
    to: Type,
    i: nat,
)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        calls::case_from(a, args, types, to, i) == calls::case_from(b, args, types, to, i),
    decreases args.len() - i,
{
    lemma_converted_all(a, b);
    lemma_parts_of_calls(a, b);
    if i + 2 < args.len() {
        lemma_case_from(a, b, args, types, to, i + 2);
    }
}

proof fn lemma_rounded(a: Asked, b: Asked, args: Seq<Comes>, types: Seq<Type>)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        calls::rounded_whole(a, args, types) == calls::rounded_whole(b, args, types),
        calls::by_its_row(a, "round"@, args, types) == calls::by_its_row(
            b,
            "round"@,
            args,
            types,
        ),
{
    lemma_by_its_row(a, b, "round"@, args, types);
}

proof fn lemma_by_its_row(a: Asked, b: Asked, name: Text, args: Seq<Comes>, types: Seq<Type>)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        calls::by_its_row(a, name, args, types) == calls::by_its_row(b, name, args, types),
{
    lemma_converted_all(a, b);
    if let Some(of) = values::row_for(a.rows, "function"@, name, args.len()) {
        assert(Seq::new(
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
                        converted(a, args[i], types[i], super::meaning::type_named(want))
                    }
                },
        ) =~= Seq::new(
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
                        converted(b, args[i], types[i], super::meaning::type_named(want))
                    }
                },
        ));
    }
    assert(calls::by_its_row(a, name, args, types) =~= calls::by_its_row(b, name, args, types));
}

proof fn lemma_binned_from(a: Asked, b: Asked, row: Text, v: Comes, w: Comes, width: Value)
    requires
        blind(a, b),
    ensures
        calls::binned_from(a, row, v, w, width) == calls::binned_from(b, row, v, w, width),
{
    assert forall|f: Fate<Value>| #![trigger calls::binned_from(a, row, v, w, width)(f)]
        calls::binned_from(a, row, v, w, width)(f) == calls::binned_from(b, row, v, w, width)(
            f,
        ) by {}
    assert(calls::binned_from(a, row, v, w, width) =~= calls::binned_from(b, row, v, w, width));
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
        alike(a, b),
        blind(a, b),
        !reads_unnamed(name),
    ensures
        builtin(a, name, args, types, consts, written, typed) == builtin(
            b,
            name,
            args,
            types,
            consts,
            written,
            typed,
        ),
{
    lemma_converted_all(a, b);
    lemma_parts_of_calls(a, b);
    let n = args.len();
    let to = calls::builtin_type(
        a.rows,
        name,
        types,
        if n > 0 {
            consts[0]
        } else {
            None
        },
        typed,
        a.columns,
    );
    lemma_case_from(a, b, args, types, to, 0);
    assert(calls::as_texts(a, args, types, consts) =~= calls::as_texts(b, args, types, consts));
    assert(Seq::new(n, |i: int| calls::taken(a, args[i], types[i], to)) =~= Seq::new(
        n,
        |i: int| calls::taken(b, args[i], types[i], to),
    ));
    if (name == "bin"@ || name == "floor"@) && n == 2 && consts[1] is Some {
        let width = consts[1]->0;
        lemma_binned_from(a, b, "bin::datetime"@, args[0], args[1], width);
        lemma_binned_from(a, b, "bin::unknown"@, args[0], args[1], width);
    }
    if name == "round"@ && (n == 1 || n == 2) {
        lemma_rounded(a, b, args, types);
    }
    lemma_by_its_row(a, b, name, args, types);
    assert(builtin(a, name, args, types, consts, written, typed) =~= builtin(
        b,
        name,
        args,
        types,
        consts,
        written,
        typed,
    ));
}

// ------------------------------------------------------------------ what reads no row at all
/// What the query alone settles of an expression is the same of any row.
proof fn lemma_constant(a: Asked, b: Asked, e: Expr)
    requires
        alike(a, b),
    ensures
        meaning::constant(a, e) == meaning::constant(b, e),
        meaning::written_here(a, e) == meaning::written_here(b, e),
    decreases e,
{
    assert(meaning::outside(a) == meaning::outside(b));
    match e.says {
        Says::Minus(x) => lemma_constant(a, b, *x),
        Says::Plus(x) => lemma_constant(a, b, *x),
        Says::Member(x, _) => lemma_constant(a, b, *x),
        Says::Index(x, _) => lemma_constant(a, b, *x),
        _ => {},
    }
}

proof fn lemma_unsure(a: Asked, b: Asked, e: Expr)
    requires
        alike(a, b),
    ensures
        meaning::unsure(a, e) == meaning::unsure(b, e),
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::Minus(x) => lemma_unsure(a, b, *x),
        Says::Plus(x) => lemma_unsure(a, b, *x),
        Says::Chain(first, rest) => {
            lemma_unsure(a, b, *first);
            lemma_unsure_after(a, b, e, rest@.len());
        },
        _ => {},
    }
}

proof fn lemma_unsure_after(a: Asked, b: Asked, e: Expr, n: nat)
    requires
        alike(a, b),
    ensures
        meaning::unsure_after(a, e, n) == meaning::unsure_after(b, e, n),
    decreases e, 0nat, n,
{
    if let Says::Chain(first, rest) = e.says {
        if 0 < n <= rest@.len() {
            lemma_unsure(a, b, rest@[n - 1].1);
            lemma_unsure_after(a, b, e, (n - 1) as nat);
        }
    }
}

proof fn lemma_declared(a: Asked, b: Asked, f: Function, n: nat)
    requires
        alike(a, b),
    ensures
        meaning::declared(a, f, n) == meaning::declared(b, f, n),
    decreases n,
{
    if 0 < n <= f.takes@.len() {
        lemma_declared(a, b, f, (n - 1) as nat);
    }
}

proof fn lemma_type(a: Asked, b: Asked, e: Expr)
    requires
        alike(a, b),
    ensures
        type_of(a, e) == type_of(b, e),
    decreases e, 1nat, 0nat,
{
    assert(meaning::outside(a) == meaning::outside(b));
    match e.says {
        Says::Chain(first, rest) => lemma_chain_type(a, b, e, rest@.len()),
        Says::Minus(x) => {
            lemma_type(a, b, *x);
            lemma_constant(a, b, *x);
        },
        Says::Plus(x) => {
            lemma_type(a, b, *x);
            lemma_constant(a, b, *x);
        },
        Says::Call(_) => lemma_call_type(a, b, e),
        _ => {},
    }
}

proof fn lemma_call_type(a: Asked, b: Asked, e: Expr)
    requires
        alike(a, b),
        e.says is Call,
    ensures
        type_of(a, e) == type_of(b, e),
    decreases e, 0nat, 2nat,
{
    assert(meaning::outside(a) == meaning::outside(b));
    if let Says::Call(c) = e.says {
        match meaning::own_function(c) {
            Some(f) => {
                lemma_declared(a, b, f, f.takes@.len());
            },
            None => {
                assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] meaning::argument_types(
                    a,
                    e,
                )[i] == meaning::argument_types(b, e)[i] by {
                    if let Argument::Of(x) = c.args@[i] {
                        lemma_type(a, b, x);
                    }
                }
                assert(meaning::argument_types(a, e) =~= meaning::argument_types(b, e));
                if c.args@.len() > 0 {
                    if let Argument::Of(x) = c.args@[0] {
                        lemma_constant(a, b, x);
                    }
                }
            },
        }
        assert(meaning::call_type(a, e) == meaning::call_type(b, e));
    }
}

proof fn lemma_chain_type(a: Asked, b: Asked, e: Expr, n: nat)
    requires
        alike(a, b),
    ensures
        meaning::chain_type(a, e, n) == meaning::chain_type(b, e, n),
    decreases e, 0nat, n + 1,
{
    if let Says::Chain(first, rest) = e.says {
        if 0 < n <= rest@.len() {
            lemma_chain_type(a, b, e, (n - 1) as nat);
            lemma_type(a, b, rest@[n - 1].1);
        } else {
            lemma_type(a, b, *first);
        }
    }
}

proof fn lemma_static(a: Asked, b: Asked)
    requires
        alike(a, b),
    ensures
        forall|e: Expr| #[trigger] type_of(a, e) == type_of(b, e),
        forall|e: Expr| #[trigger] meaning::constant(a, e) == meaning::constant(b, e),
        forall|e: Expr| #[trigger] meaning::written_here(a, e) == meaning::written_here(b, e),
        forall|e: Expr| #[trigger] meaning::guessed(a, e) == meaning::guessed(b, e),
{
    assert forall|e: Expr| #[trigger] type_of(a, e) == type_of(b, e) by {
        lemma_type(a, b, e);
    }
    assert forall|e: Expr| #[trigger] meaning::constant(a, e) == meaning::constant(b, e) by {
        lemma_constant(a, b, e);
    }
    assert forall|e: Expr| #[trigger] meaning::written_here(a, e) == meaning::written_here(b, e) by {
        lemma_constant(a, b, e);
    }
    assert forall|e: Expr| #[trigger] meaning::guessed(a, e) == meaning::guessed(b, e) by {
        lemma_unsure(a, b, e);
    }
}

// ------------------------------------------------------------------ the induction
/// A `*` search is covered of a row that has no field but its columns', so where `a`'s row may
/// be searched, `b`'s is to be such a row too.
pub(in crate::kql) open spec fn searched_alike(a: Asked, b: Asked) -> bool {
    of_plain(a) && is_told_row(a.columns, a.open) ==> of_plain(b)
}

/// What is proved of an expression.
pub(in crate::kql) open spec fn agrees(a: Asked, b: Asked, e: Expr) -> bool {
    &&& meaning::value(a, e) == meaning::value(b, e)
    &&& meaning::test(a, e) == meaning::test(b, e)
    &&& searched_alike(a, b) ==> covered(b, e)
}

/// A value and a test follow from what the expression's shape gives.
proof fn lemma_finish(a: Asked, b: Asked, e: Expr)
    requires
        alike(a, b),
        blind(a, b),
        is_test(e) ==> meaning::shaped(a, e) == meaning::shaped(b, e),
        !is_test(e) ==> meaning::plain(a, e) == meaning::plain(b, e),
    ensures
        meaning::value(a, e) == meaning::value(b, e),
        meaning::test(a, e) == meaning::test(b, e),
{
    lemma_converted_all(a, b);
    lemma_type(a, b, e);
}

/// The value of a `let`, and the body of a function, are asked outside every row.
proof fn lemma_inside(a: Asked, b: Asked, x: Asked, y: Asked)
    requires
        hides(a, b),
        x == (Asked { given: x.given, ..inside(a) }),
        y == (Asked { given: x.given, ..inside(b) }),
    ensures
        hides(x, y),
        searched_alike(x, y),
{
    lemma_blind_here(a, b, x, y);
    reveal(is_told_row);
}

// ------------------------------------------------------------------ the names of covered calls
/// No covered call reads a cell that the query does not name by a column.
proof fn lemma_covered_name(q: Asked, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        meaning::own_function(c) is None,
        covered(q, e),
    ensures
        !reads_unnamed(c.name@),
{
    if reads_unnamed(c.name@) {
        lemma_not_known(q.rows, c.name@, c.args@, meaning::arguments(q, e), meaning::argument_types(q, e), meaning::constants(q, c));
        lemma_not_said(q, c.name@, values_of(c.args@));
        assert(!asks_type(c)) by {
            lemma_not_extract(c.name@);
        }
        assert(!is_reading(q, c)) by {
            lemma_no_conversion(c.name@);
        }
    }
}

/// The functions that read a cell that no column names.
pub(in crate::kql) open spec fn reads_unnamed(name: Text) -> bool {
    name == "ingestion_time"@ || name == "column_ifexists"@ || name == "columnifexists"@
}

proof fn lemma_not_known(
    rows: crate::profile::RowsSay,
    name: Text,
    given: Seq<Argument>,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
)
    requires
        reads_unnamed(name),
    ensures
        !is_known(rows, name, given, args, types, consts),
{
    reveal(super::told_calls::is_told);
    lemma_time_name(name, given);
    lemma_no_conversion(name);
    reveal_strlit("ingestion_time");
    reveal_strlit("column_ifexists");
    reveal_strlit("columnifexists");
    assert(super::calls::is_named(Known::IngestionTime, "ingestion_time"@));
    assert(super::calls::is_named(Known::ColumnIfExists, "column_ifexists"@));
    assert(super::calls::is_named(Known::ColumnIfExists, "columnifexists"@));
    assert(!super::told_calls::is_a_row(name));
    assert(!super::told_calls::converts(name));
}

proof fn lemma_not_said(q: Asked, name: Text, of: Seq<Expr>)
    requires
        reads_unnamed(name),
    ensures
        !is_chosen(q, name, of),
        forall|args: Seq<Comes>, types: Seq<Type>, consts: Seq<Option<Value>>|
            !#[trigger] is_worded(q, name, args, types, consts),
{
    reveal(is_chosen);
    lemma_choice_name(name, of.len());
    assert forall|args: Seq<Comes>, types: Seq<Type>, consts: Seq<Option<Value>>|
        !#[trigger] is_worded(q, name, args, types, consts) by {
        lemma_is_worded(q, name, args, types, consts);
        lemma_word_name(name, args.len());
    }
}

proof fn lemma_not_extract(name: Text)
    requires
        reads_unnamed(name),
    ensures
        name != "extract"@,
{
    letters!["extract" "ingestion_time" "column_ifexists" "columnifexists"];
}

proof fn lemma_time_name(name: Text, args: Seq<Argument>)
    ensures
        timed_by(name, args) is Some ==> name != "ingestion_time"@ && name != "column_ifexists"@
            && name != "columnifexists"@,
{
    letters!["now" "ago" "bin" "floor" "datetime_diff" "datetime_part" "datepart"
        "ingestion_time" "column_ifexists" "columnifexists"];
}

proof fn lemma_no_conversion(name: Text)
    ensures
        name == "ingestion_time"@ || name == "column_ifexists"@ || name == "columnifexists"@
            ==> calls::conversion_target(name) is None && !calls::is_parse_json(name),
{
    letters!["tostring" "toint" "tolong" "toreal" "todouble" "todecimal" "tobool" "toboolean"
        "todatetime" "totimespan" "totime" "toguid" "parse_json" "todynamic" "parsejson"
        "ingestion_time" "column_ifexists" "columnifexists"];
}

proof fn lemma_choice_name(name: Text, n: nat)
    ensures
        choice_named(name, n) is Some ==> name != "ingestion_time"@ && name != "column_ifexists"@
            && name != "columnifexists"@,
{
    letters!["isempty" "isnotempty" "notempty" "isnull" "isnotnull" "notnull" "iff" "iif" "case"
        "coalesce" "ingestion_time" "column_ifexists" "columnifexists"];
}

proof fn lemma_word_name(name: Text, n: nat)
    ensures
        word_named(name, n) is Some ==> name != "ingestion_time"@ && name != "column_ifexists"@
            && name != "columnifexists"@,
{
    letters!["strcat" "strcat_delim" "split" "substring" "replace_string" "replace_regex"
        "replace" "trim" "trim_start" "trim_end" "extract" "extract_all" "extractall"
        "ingestion_time" "column_ifexists" "columnifexists"];
}

/// `extract` with a type reads its first three values alone: the fourth is the type.
proof fn lemma_extract(
    q: Asked,
    name: Text,
    one: Seq<Comes>,
    other: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
)
    requires
        name == "extract"@,
        typed is Some,
        one.len() == 4,
        other.len() == 4,
        one[0] == other[0] && one[1] == other[1] && one[2] == other[2],
    ensures
        builtin(q, name, one, types, consts, written, typed) == builtin(
            q,
            name,
            other,
            types,
            consts,
            written,
            typed,
        ),
{
    letters!["tostring" "toint" "tolong" "toreal" "todouble" "todecimal" "tobool" "toboolean"
        "todatetime" "totimespan" "totime" "toguid" "parse_json" "todynamic" "parsejson"
        "isnull" "isnotnull" "notnull" "isempty" "isnotempty" "notempty" "not" "iff" "iif" "case"
        "coalesce" "strcat" "strcat_delim" "now" "ago" "ingestion_time" "bin" "floor"
        "column_ifexists" "columnifexists" "toscalar" "materialize" "substring" "split"
        "replace_string" "replace_regex" "replace" "extract"];
    assert(calls::conversion_target(name) is None);
    assert(calls::as_texts(q, one, types, consts)[2] == calls::as_texts(q, other, types, consts)[2]);
}

// ------------------------------------------------------------------ the conditions of calls
proof fn lemma_words(a: Asked, b: Asked)
    requires
        alike(a, b),
        blind(a, b),
    ensures
        forall|name: Text, args: Seq<Comes>, types: Seq<Type>, consts: Seq<Option<Value>>|
            #[trigger] is_worded(a, name, args, types, consts) == is_worded(
                b,
                name,
                args,
                types,
                consts,
            ),
        forall|word: Wording, args: Seq<Comes>, types: Seq<Type>, consts: Seq<Option<Value>>|
            #[trigger] fits_word(a, word, args, types, consts) == fits_word(
                b,
                word,
                args,
                types,
                consts,
            ),
{
    lemma_converted_all(a, b);
    assert forall|word: Wording, args: Seq<Comes>, types: Seq<Type>, consts: Seq<Option<Value>>|
        #[trigger] fits_word(a, word, args, types, consts) == fits_word(
            b,
            word,
            args,
            types,
            consts,
        ) by {
        assert(texts_said(a, args, types, consts) =~= texts_said(b, args, types, consts));
    }
    assert forall|name: Text, args: Seq<Comes>, types: Seq<Type>, consts: Seq<Option<Value>>|
        #[trigger] is_worded(a, name, args, types, consts) == is_worded(
            b,
            name,
            args,
            types,
            consts,
        ) by {
        lemma_is_worded(a, name, args, types, consts);
        lemma_is_worded(b, name, args, types, consts);
    }
}

proof fn lemma_said(a: Asked, b: Asked)
    requires
        alike(a, b),
    ensures
        forall|of: Seq<Expr>| #[trigger] types_said(a, of) == types_said(b, of),
        forall|of: Seq<Expr>| #[trigger] constants_said(a, of) == constants_said(b, of),
{
    lemma_static(a, b);
    assert forall|of: Seq<Expr>| #[trigger] types_said(a, of) == types_said(b, of) by {
        assert(types_said(a, of) =~= types_said(b, of));
    }
    assert forall|of: Seq<Expr>| #[trigger] constants_said(a, of) == constants_said(b, of) by {
        assert(constants_said(a, of) =~= constants_said(b, of));
    }
}

proof fn lemma_chosen(a: Asked, b: Asked, name: Text, of: Seq<Expr>)
    requires
        alike(a, b),
        values_said(a, of) == values_said(b, of),
    ensures
        is_chosen(a, name, of) == is_chosen(b, name, of),
{
    lemma_static(a, b);
    lemma_said(a, b);
    reveal(is_chosen);
    if let Some(choice) = choice_named(name, of.len()) {
        assert(settles_no_loose(a, picked(of)) == settles_no_loose(b, picked(of)));
        assert(settles_no_loose(a, of) == settles_no_loose(b, of));
        assert(fits_choice(a, choice, of) == fits_choice(b, choice, of));
    }
}

// ------------------------------------------------------------------ sets
/// What a set says where its members are written in the query, or are a table's.
proof fn lemma_members(a: Asked, b: Asked, e: Expr, op: Text, left: Expr, set: Set)
    requires
        alike(a, b),
        blind(a, b),
        e.says matches Says::Among(_, _, s) && s == set,
        set_texts(a, set) is Some || set is Table,
    ensures
        meaning::members(a, e) == meaning::members(b, e),
{
    lemma_static(a, b);
    assert(meaning::outside(a) == meaning::outside(b));
    match set {
        Set::Listed(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies (#[trigger] of@[i]).says is Literal
                || of@[i].says is Dynamic by {
                if !(of@.len() == 1 && of@[0].says is Dynamic) {
                    assert(writes_text(a, of@[i]));
                }
            }
            assert forall|i: int| 0 <= i < of@.len() implies meaning::member_values(a, e)[i]
                == meaning::member_values(b, e)[i] by {
                let one = of@[i];
                assert(one.says is Literal || one.says is Dynamic);
                assert(meaning::plain(a, one) =~= meaning::plain(b, one));
                assert(meaning::value(a, one) == meaning::value(b, one));
            }
            assert(meaning::member_values(a, e) =~= meaning::member_values(b, e));
            assert(meaning::member_kinds(a, e) =~= meaning::member_kinds(b, e));
            if of@.len() == 1 {
                assert(of@[0].says is Literal || of@[0].says is Dynamic);
                assert(meaning::table_named(a, of@[0]) is None);
                assert(meaning::table_named(b, of@[0]) is None);
            }
        },
        Set::Table(t) => {},
    }
}

/// The arguments of a call that a covered one reads.
pub(in crate::kql) open spec fn is_value_at(c: Call, i: int) -> bool {
    0 <= i < c.args@.len() && !(i == 3 && asks_type(c))
}

// ------------------------------------------------------------------ arm by arm
/// Whether a comparison is covered depends on what its sides come to.
proof fn lemma_conditions(a: Asked, b: Asked, op: Text, left: Expr, right: Expr)
    requires
        alike(a, b),
        blind(a, b),
        meaning::value(a, left) == meaning::value(b, left),
        meaning::value(a, right) == meaning::value(b, right),
    ensures
        compares(a, op, left, right) == compares(b, op, left, right),
        searches(a, op, left, right) == searches(b, op, left, right),
        matches_pattern(a, op, left, right) == matches_pattern(b, op, left, right),
{
    lemma_static(a, b);
    lemma_converted_all(a, b);
    assert(super::compared::brought_of(
        a,
        op,
        meaning::value(a, left),
        type_of(a, left),
        meaning::value(a, right),
        type_of(a, right),
    ) == super::compared::brought_of(
        b,
        op,
        meaning::value(a, left),
        type_of(a, left),
        meaning::value(a, right),
        type_of(a, right),
    ));
}

proof fn lemma_compare(a: Asked, b: Asked, e: Expr, op: Text, left: Expr, right: Expr)
    requires
        hides(a, b),
        e.says matches Says::Compare(o, l, r) && o@ == op && *l == left && *r == right,
        covered(a, e),
        meaning::value(a, right) == meaning::value(b, right),
        searched_alike(a, b) ==> covered(b, right),
        !(left.says is Star) ==> meaning::value(a, left) == meaning::value(b, left) && (
        searched_alike(a, b) ==> covered(b, left)),
    ensures
        meaning::shaped(a, e) == meaning::shaped(b, e),
        searched_alike(a, b) ==> covered(b, e),
{
    lemma_static(a, b);
    if left.says is Star {
        reveal(searches_row);
        lemma_star(a, b, op, meaning::value(a, right), type_of(a, right), meaning::constant(a, right));
        assert(meaning::shaped(a, e) =~= meaning::shaped(b, e));
    } else {
        lemma_conditions(a, b, op, left, right);
        let (x, tx, cx) = (
            meaning::value(a, left),
            type_of(a, left),
            meaning::constant(a, left),
        );
        let (y, ty, cy) = (
            meaning::value(a, right),
            type_of(a, right),
            meaning::constant(a, right),
        );
        lemma_matches_regex(a, b, x, tx, cy);
        lemma_on_text(a, b);
        lemma_compared_sides(a, b, op, x, tx, cx, y, ty, cy);
        lemma_compared(a, b, op, x, Type::Unknown, y, ty);
        assert(meaning::shaped(a, e) =~= meaning::shaped(b, e));
    }
}

proof fn lemma_set_said(a: Asked, b: Asked, set: Set)
    requires
        alike(a, b),
    ensures
        set_texts(a, set) == set_texts(b, set),
{
    lemma_static(a, b);
    if let Set::Listed(of) = set {
        assert forall|i: int| 0 <= i < of@.len() implies writes_text(a, #[trigger] of@[i])
            == writes_text(b, of@[i]) by {}
        assert(of@.map_values(|e: Expr| text_said(meaning::constant(a, e))) =~= of@.map_values(
            |e: Expr| text_said(meaning::constant(b, e)),
        ));
        if forall|i: int| 0 <= i < of@.len() ==> writes_text(a, #[trigger] of@[i]) {
            assert forall|i: int| 0 <= i < of@.len() implies writes_text(b, #[trigger] of@[i]) by {
                assert(writes_text(a, of@[i]));
            }
        }
        if forall|i: int| 0 <= i < of@.len() ==> writes_text(b, #[trigger] of@[i]) {
            assert forall|i: int| 0 <= i < of@.len() implies writes_text(a, #[trigger] of@[i]) by {
                assert(writes_text(b, of@[i]));
            }
        }
    }
}

/// Whether Kusto refuses a list is a matter of types and names.
proof fn lemma_refused(a: Asked, b: Asked, op: Text, tx: Type, set: Set)
    requires
        alike(a, b),
    ensures
        meaning::refused_among(a, op, tx, set) == meaning::refused_among(b, op, tx, set),
{
    if let Set::Listed(of) = set {
        assert forall|m: Expr, first: bool| #[trigger]
            meaning::refused_member(a, tx, m, first) == meaning::refused_member(b, tx, m, first) by {
            lemma_type(a, b, m);
        }
    }
}

proof fn lemma_in_set(a: Asked, b: Asked, e: Expr, op: Text, left: Expr, set: Set)
    requires
        hides(a, b),
        e.says matches Says::Among(o, l, s) && o@ == op && *l == left && s == set,
        set_texts(a, set) is Some || set is Table,
        !(left.says is Star),
        meaning::value(a, left) == meaning::value(b, left),
        searched_alike(a, b) ==> covered(b, left),
    ensures
        meaning::shaped(a, e) == meaning::shaped(b, e),
{
    lemma_members(a, b, e, op, left, set);
    let (x, tx, cx) = (meaning::value(a, left), type_of(a, left), meaning::constant(a, left));
    lemma_type(a, b, left);
    lemma_constant(a, b, left);
    lemma_unsure(a, b, left);
    lemma_among(a, b, op, x, tx, cx, meaning::members(a, e));
    lemma_among(a, b, op, x, Type::Unknown, cx, meaning::members(a, e));
    lemma_refused(a, b, op, tx, set);
    lemma_shaped_set(a, b, e, op, left, set);
}

/// The test, of parts that agree.
proof fn lemma_shaped_set(a: Asked, b: Asked, e: Expr, op: Text, left: Expr, set: Set)
    requires
        e.says matches Says::Among(o, l, s) && o@ == op && *l == left && s == set,
        !(left.says is Star),
        meaning::value(a, left) == meaning::value(b, left),
        type_of(a, left) == type_of(b, left),
        meaning::constant(a, left) == meaning::constant(b, left),
        meaning::unsure(a, left) == meaning::unsure(b, left),
        meaning::members(a, e) == meaning::members(b, e),
        meaning::refused_among(a, op, type_of(a, left), set) == meaning::refused_among(
            b,
            op,
            type_of(a, left),
            set,
        ),
        texts::among(
            a,
            op,
            meaning::value(a, left),
            type_of(a, left),
            meaning::constant(a, left),
            meaning::members(a, e),
        ) == texts::among(
            b,
            op,
            meaning::value(a, left),
            type_of(a, left),
            meaning::constant(a, left),
            meaning::members(a, e),
        ),
        texts::among(
            a,
            op,
            meaning::value(a, left),
            Type::Unknown,
            meaning::constant(a, left),
            meaning::members(a, e),
        ) == texts::among(
            b,
            op,
            meaning::value(a, left),
            Type::Unknown,
            meaning::constant(a, left),
            meaning::members(a, e),
        ),
    ensures
        meaning::shaped(a, e) == meaning::shaped(b, e),
{
    assert(meaning::shaped(a, e) =~= meaning::shaped(b, e));
}

/// What [`covered`] asks of a set, beside the tested value.
spec fn set_covered(q: Asked, op: Text, left: Expr, set: Set) -> bool {
    among_rows(q, op, left, set) || (set_texts(q, set) matches Some(ss) && (((op == "in"@ || op
        == "!in"@) && no_list(meaning::value(q, left), false)) || ((op == "has_any"@ || op
        == "has_all"@) && finds_texts(q, left, ss))))
}

proof fn lemma_covered_set(q: Asked, e: Expr, op: Text, left: Expr, set: Set)
    requires
        e.says matches Says::Among(o, l, s) && o@ == op && *l == left && s == set,
    ensures
        covered(q, e) == (covered(q, left) && type_of(q, left) == Type::Str && set_covered(
            q,
            op,
            left,
            set,
        )),
{
}

proof fn lemma_no_star(q: Asked, x: Expr)
    requires
        covered(q, x),
    ensures
        !(x.says is Star),
{
}

proof fn lemma_in_set_covered(a: Asked, b: Asked, op: Text, left: Expr, set: Set)
    requires
        alike(a, b),
        blind(a, b),
        meaning::value(a, left) == meaning::value(b, left),
        set_covered(a, op, left, set),
    ensures
        set_covered(b, op, left, set),
{
    lemma_type(a, b, left);
    lemma_constant(a, b, left);
    assert(meaning::outside(a) == meaning::outside(b));
    lemma_set_said(a, b, set);
    assert(among_rows(a, op, left, set) == among_rows(b, op, left, set));
    if let Some(ss) = set_texts(a, set) {
        assert(finds_texts(a, left, ss) == finds_texts(b, left, ss));
    }
}

proof fn lemma_between(
    a: Asked,
    b: Asked,
    e: Expr,
    op: Text,
    of: Expr,
    low: Expr,
    high: Expr,
)
    requires
        hides(a, b),
        e.says matches Says::Between(o, x, l, h) && o@ == op && *x == of && *l == low && *h == high,
        covered(a, e),
        meaning::value(a, of) == meaning::value(b, of),
        meaning::value(a, low) == meaning::value(b, low),
        meaning::value(a, high) == meaning::value(b, high),
        searched_alike(a, b) ==> covered(b, of) && covered(b, low) && covered(b, high),
    ensures
        meaning::shaped(a, e) == meaning::shaped(b, e),
        searched_alike(a, b) ==> covered(b, e),
{
    lemma_static(a, b);
    lemma_conditions(a, b, ">="@, of, low);
    lemma_conditions(a, b, "<="@, of, high);
    let (x, tx, cx) = (meaning::value(a, of), type_of(a, of), meaning::constant(a, of));
    let (y, ty, cy) = (meaning::value(a, low), type_of(a, low), meaning::constant(a, low));
    let (z, tz, cz) = (meaning::value(a, high), type_of(a, high), meaning::constant(a, high));
    let moved = values::sum(a, super::tree::Sign::Plus, y, ty, z, Type::Span, None);
    lemma_sum(a, b, super::tree::Sign::Plus, y, ty, z, Type::Span, None);
    lemma_compared_sides(a, b, ">="@, x, tx, cx, y, ty, cy);
    lemma_compared_sides(a, b, "<="@, x, tx, cx, z, tz, cz);
    lemma_compared_sides(a, b, "<="@, x, tx, cx, moved, Type::Time, None);
    assert(meaning::shaped(a, e) =~= meaning::shaped(b, e));
}

/// A chain of values that agree agrees, as far as it goes.
proof fn lemma_chain(a: Asked, b: Asked, e: Expr, first: Expr, rest: Seq<(Sign, Expr)>, n: nat)
    requires
        alike(a, b),
        blind(a, b),
        e.says matches Says::Chain(f, r) && *f == first && r@ == rest,
        meaning::value(a, first) == meaning::value(b, first),
        forall|k: int|
            0 <= k < rest.len() ==> meaning::value(a, (#[trigger] rest[k]).1) == meaning::value(
                b,
                rest[k].1,
            ),
    ensures
        meaning::chain(a, e, n) == meaning::chain(b, e, n),
    decreases n,
{
    lemma_static(a, b);
    if 0 < n <= rest.len() {
        lemma_chain(a, b, e, first, rest, (n - 1) as nat);
        lemma_chain_type(a, b, e, (n - 1) as nat);
        let k = n - 1;
        assert(meaning::value(a, rest[k].1) == meaning::value(b, rest[k].1));
        lemma_sum(
            a,
            b,
            rest[k].0,
            meaning::chain(a, e, (n - 1) as nat),
            meaning::chain_type(a, e, (n - 1) as nat),
            meaning::value(a, rest[k].1),
            type_of(a, rest[k].1),
            meaning::constant(a, rest[k].1),
        );
    }
}

proof fn lemma_chained(a: Asked, b: Asked, e: Expr, first: Expr, rest: Seq<(Sign, Expr)>)
    requires
        alike(a, b),
        blind(a, b),
        e.says matches Says::Chain(f, r) && *f == first && r@ == rest,
        covered(a, e),
        meaning::value(a, first) == meaning::value(b, first),
        searched_alike(a, b) ==> covered(b, first),
        forall|k: int|
            0 <= k < rest.len() ==> meaning::value(a, (#[trigger] rest[k]).1) == meaning::value(
                b,
                rest[k].1,
            ) && (searched_alike(a, b) ==> covered(b, rest[k].1)),
    ensures
        meaning::plain(a, e) == meaning::plain(b, e),
        searched_alike(a, b) ==> covered(b, e),
{
    lemma_chain(a, b, e, first, rest, rest.len());
    lemma_long(a, b, e, first, rest);
    assert(meaning::plain(a, e) =~= meaning::plain(b, e));
    lemma_type(a, b, first);
    assert forall|i: int| 0 <= i < parts_of(e).len() implies #[trigger] types_of(a, e)[i]
        == types_of(b, e)[i] by {
        if i > 0 {
            assert(parts_of(e)[i] == rest[i - 1].1);
        }
        lemma_type(a, b, parts_of(e)[i]);
    }
    assert(types_of(a, e) =~= types_of(b, e));
}

proof fn lemma_long(a: Asked, b: Asked, e: Expr, first: Expr, rest: Seq<(Sign, Expr)>)
    requires
        e.says matches Says::Chain(f, r) && *f == first && r@ == rest,
        meaning::value(a, first) == meaning::value(b, first),
        forall|k: int|
            0 <= k < rest.len() ==> meaning::value(a, (#[trigger] rest[k]).1) == meaning::value(
                b,
                rest[k].1,
            ),
    ensures
        meaning::long_sum(a, e) == meaning::long_sum(b, e),
{
    assert forall|vs: Seq<int>| #[trigger]
        meaning::overflows(a, e, vs) == meaning::overflows(b, e, vs) by {}
    assert forall|f: Fate<Value>| #![trigger meaning::long_sum(a, e)(f)]
        meaning::long_sum(a, e)(f) == meaning::long_sum(b, e)(f) by {}
    assert(meaning::long_sum(a, e) =~= meaning::long_sum(b, e));
}

// ------------------------------------------------------------------ calls
/// A function of the query's own binds the same, its arguments agreeing.
proof fn lemma_bound(a: Asked, b: Asked, e: Expr, c: Call, f: Function, n: nat)
    requires
        alike(a, b),
        blind(a, b),
        meaning::own_function(c) == Some(f),
        n <= f.takes@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> (#[trigger] c.args@[i] matches Argument::Of(x)
                && meaning::value(a, x) == meaning::value(b, x)),
        forall|i: int| 0 <= i < n ==> !(#[trigger] f.takes@[i]).is_table,
    ensures
        meaning::bound_call(a, c, n, 0) == meaning::bound_call(b, c, n, 0),
    decreases n,
{
    lemma_converted_all(a, b);
    assert(meaning::outside(a) == meaning::outside(b));
    if 0 < n {
        lemma_bound(a, b, e, c, f, (n - 1) as nat);
        let p = f.takes@[n - 1];
        assert(!p.is_table);
        let k = (n - 1) as nat;
        let at = if k < meaning::positional(c.args@, 0) {
            Some(k)
        } else {
            meaning::named(c.args@, p.name@, 0)
        };
        if let Some(i) = at {
            if i < c.args@.len() {
                assert(c.args@[i as int] matches Argument::Of(x) && meaning::value(a, x)
                    == meaning::value(b, x));
                if let Argument::Of(x) = c.args@[i as int] {
                    lemma_type(a, b, x);
                    lemma_constant(a, b, x);
                }
            }
        }
    }
}

/// No parameter of a covered function is a table.
proof fn lemma_parameters(a: Asked, e: Expr, c: Call, f: Function, v: Expr)
    requires
        e.says == Says::Call(c),
        meaning::own_function(c) == Some(f),
        covered(a, e),
    ensures
        forall|i: int| 0 <= i < f.takes@.len() ==> !(#[trigger] f.takes@[i]).is_table,
{
    assert(covers_own(a, e));
    assert forall|i: int| 0 <= i < f.takes@.len() implies !(#[trigger] f.takes@[i]).is_table by {
        if i < c.args@.len() {
            assert(c.args@[i] matches Argument::Of(x) && takes(f.takes@[i], type_of(a, x)));
        } else {
            assert(has_default(f.takes@[i]));
        }
    }
}

proof fn lemma_own(a: Asked, b: Asked, e: Expr, c: Call, f: Function, v: Expr)
    requires
        alike(a, b),
        blind(a, b),
        e.says == Says::Call(c),
        meaning::own_function(c) == Some(f),
        f.body == Body::Value(v),
        covered(a, e),
        forall|i: int|
            0 <= i < c.args@.len() ==> (#[trigger] c.args@[i] matches Argument::Of(x)
                && meaning::value(a, x) == meaning::value(b, x)),
    ensures
        meaning::bound(a, e, f.takes@.len()) == meaning::bound(b, e, f.takes@.len()),
        entered(b, e) == (Asked { given: entered(a, e).given, ..inside(b) }),
        meaning::plain(a, e) == meaning::plain(b, e),
{
    lemma_parameters(a, e, c, f, v);
    lemma_bound(a, b, e, c, f, f.takes@.len());
    assert(meaning::outside(a) == meaning::outside(b));
    assert(meaning::call(a, e) == meaning::call(b, e));
}

proof fn lemma_own_covered(a: Asked, b: Asked, e: Expr, c: Call, f: Function, v: Expr)
    requires
        alike(a, b),
        blind(a, b),
        e.says == Says::Call(c),
        meaning::own_function(c) == Some(f),
        f.body == Body::Value(v),
        covered(a, e),
        searched_alike(a, b),
        forall|i: int|
            0 <= i < c.args@.len() ==> (#[trigger] c.args@[i] matches Argument::Of(x) && covered(
                b,
                x,
            )),
        entered(b, e) == (Asked { given: entered(a, e).given, ..inside(b) }),
        meaning::value(entered(a, e), v) == meaning::value(entered(b, e), v),
        covered(entered(b, e), v),
    ensures
        covered(b, e),
{
    assert(covers_own(a, e));
    assert(meaning::outside(entered(a, e)) == meaning::outside(entered(b, e)));
    lemma_type(meaning::outside(entered(a, e)), meaning::outside(entered(b, e)), v);
    lemma_type(entered(a, e), entered(b, e), v);
    lemma_constant(entered(a, e), entered(b, e), v);
    lemma_type(a, b, e);
    assert(covers_own(b, e)) by {
        assert forall|i: int| 0 <= i < c.args@.len() implies (#[trigger] c.args@[i] matches Argument::Of(
            x,
        ) && covered(b, x) && takes(f.takes@[i], type_of(b, x))) by {
            assert(c.args@[i] matches Argument::Of(x) && takes(f.takes@[i], type_of(a, x)));
            if let Argument::Of(x) = c.args@[i] {
                lemma_type(a, b, x);
            }
        }
    }
}

/// The values of the arguments that a covered call reads agree.
pub(in crate::kql) open spec fn args_agree(a: Asked, b: Asked, c: Call) -> bool {
    forall|i: int| #[trigger]
        is_value_at(c, i) ==> (c.args@[i] matches Argument::Of(x) && meaning::value(a, x)
            == meaning::value(b, x))
}

/// What a call reads of its arguments' shapes alone is the same of any row.
proof fn lemma_shapes(a: Asked, b: Asked, e: Expr, c: Call)
    requires
        alike(a, b),
        e.says == Says::Call(c),
    ensures
        meaning::argument_types(a, e) == meaning::argument_types(b, e),
        meaning::constants(a, c) == meaning::constants(b, c),
        meaning::writtens(a, c) == meaning::writtens(b, c),
        meaning::reread(a, c) == meaning::reread(b, c),
{
    assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] meaning::argument_types(a, e)[i]
        == meaning::argument_types(b, e)[i] by {
        if let Argument::Of(x) = c.args@[i] {
            lemma_type(a, b, x);
        }
    }
    assert(meaning::argument_types(a, e) =~= meaning::argument_types(b, e));
    assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] meaning::constants(a, c)[i]
        == meaning::constants(b, c)[i] && meaning::writtens(a, c)[i] == meaning::writtens(b, c)[i] by {
        if let Argument::Of(x) = c.args@[i] {
            lemma_constant(a, b, x);
        }
    }
    assert(meaning::constants(a, c) =~= meaning::constants(b, c));
    assert(meaning::writtens(a, c) =~= meaning::writtens(b, c));
    if c.args@.len() == 1 {
        if let Argument::Of(t) = c.args@[0] {
            if let Says::Call(inner) = t.says {
                if inner.args@.len() == 1 {
                    if let Argument::Of(x) = inner.args@[0] {
                        lemma_type(a, b, x);
                    }
                }
            }
        }
    }
}

proof fn lemma_window(a: Asked, b: Asked, e: Expr, c: Call)
    requires
        alike(a, b),
        e.says == Says::Call(c),
        meaning::arguments(a, e) == meaning::arguments(b, e),
    ensures
        meaning::window(a, e) == meaning::window(b, e),
{
    lemma_shapes(a, b, e, c);
    assert(meaning::argument(a, e, 2) == meaning::argument(b, e, 2)) by {
        if c.args@.len() > 2 {
            assert(meaning::arguments(a, e)[2] == meaning::arguments(b, e)[2]);
        }
    }
    assert(meaning::constant_argument(a, c, 0) == meaning::constant_argument(b, c, 0)
        && meaning::constant_argument(a, c, 1) == meaning::constant_argument(b, c, 1)) by {
        if c.args@.len() > 0 {
            assert(meaning::constants(a, c)[0] == meaning::constants(b, c)[0]);
        }
        if c.args@.len() > 1 {
            assert(meaning::constants(a, c)[1] == meaning::constants(b, c)[1]);
        }
    }
    if c.args@.len() > 0 {
        if let Argument::Of(x) = c.args@[0] {
            lemma_type(a, b, x);
        }
    }
    if let Some((rows, i)) = a.around {
        assert forall|fates: Seq<Fate<Value>>, f: Fate<Value>| #[trigger]
            meaning::summed_before(a, e, rows, i, fates, f) == meaning::summed_before(
                b,
                e,
                rows,
                i,
                fates,
                f,
            ) by {}
    }
    assert(meaning::window(a, e) =~= meaning::window(b, e));
}

/// A call of KQL's comes to the same.
proof fn lemma_called(a: Asked, b: Asked, e: Expr, c: Call)
    requires
        alike(a, b),
        blind(a, b),
        e.says == Says::Call(c),
        meaning::own_function(c) is None,
        covered(a, e),
        args_agree(a, b, c),
        c.args@.len() == 1 && meaning::reread(a, c) && calls::is_parse_json(c.name@)
            ==> meaning::parsed_again(a, e) == meaning::parsed_again(b, e),
    ensures
        meaning::plain(a, e) == meaning::plain(b, e),
        !asks_type(c) ==> meaning::arguments(a, e) == meaning::arguments(b, e),
{
    lemma_covered_name(a, e, c);
    lemma_shapes(a, b, e, c);
    let (x, y) = (meaning::arguments(a, e), meaning::arguments(b, e));
    assert forall|i: int| #[trigger] is_value_at(c, i) implies x[i] == y[i] by {
        assert(c.args@[i] matches Argument::Of(v) && meaning::value(a, v) == meaning::value(b, v));
    }
    if !asks_type(c) {
        assert forall|i: int| 0 <= i < c.args@.len() implies x[i] == y[i] by {
            assert(is_value_at(c, i));
        }
        assert(x =~= y);
    }
    if calls::is_window(c.name@) {
        assert(!asks_type(c)) by {
            if asks_type(c) {
                lemma_extract_no_window(c.name@);
            }
        }
        lemma_window(a, b, e, c);
    } else {
        let types = meaning::argument_types(a, e);
        let consts = meaning::constants(a, c);
        let written = meaning::writtens(a, c);
        let typed = calls::typed_by(c.args@);
        lemma_builtin(a, b, c.name@, x, types, consts, written, typed);
        lemma_builtin(a, b, c.name@, x, types, consts, written, None);
        if asks_type(c) {
            assert(is_value_at(c, 0) && is_value_at(c, 1) && is_value_at(c, 2));
            assert(typed is Some);
            lemma_extract(b, c.name@, x, y, types, consts, written, typed);
            lemma_extract_no_window(c.name@);
        } else if calls::is_parse_json(c.name@) && c.args@.len() == 1 && meaning::reread(a, c) {
            let again = meaning::parsed_again(a, e);
            lemma_parts_of_calls(a, b);
            assert(calls::reparsed(a, again) == calls::reparsed(b, again));
        }
        assert(meaning::call(a, e) =~= meaning::call(b, e));
    }
}

proof fn lemma_extract_no_window(name: Text)
    requires
        name == "extract"@,
    ensures
        !calls::is_window(name),
        !calls::is_parse_json(name),
        timed_by(name, Seq::<Argument>::empty()) is None,
        forall|given: Seq<Argument>| #[trigger] timed_by(name, given) is None,
        forall|n: nat| n == 4 ==> #[trigger] choice_named(name, n) is None,
{
    letters!["extract" "prev" "next" "row_number" "row_cumsum" "parse_json" "todynamic"
        "parsejson" "now" "ago" "bin" "floor" "datetime_diff" "datetime_part" "datepart" "isempty"
        "isnotempty" "notempty" "isnull" "isnotnull" "notnull" "iff" "iif" "case" "coalesce"];
}

/// The ways in which a call of KQL's is covered, as [`covered`] lists them.
spec fn call_told(q: Asked, e: Expr, c: Call) -> bool {
    ||| is_known(
        q.rows,
        c.name@,
        c.args@,
        meaning::arguments(q, e),
        meaning::argument_types(q, e),
        meaning::constants(q, c),
    )
    ||| is_chosen(q, c.name@, values_of(c.args@))
    ||| calls::typed_by(c.args@) is None && is_worded(
        q,
        c.name@,
        values_said(q, values_of(c.args@)),
        types_said(q, values_of(c.args@)),
        constants_said(q, values_of(c.args@)),
    )
    ||| is_reading(q, c)
    ||| asks_type(c) && fits_word(
        q,
        Wording::Extract,
        values_said(q, values_of(c.args@).take(3)),
        types_said(q, values_of(c.args@).take(3)),
        constants_said(q, values_of(c.args@).take(3)),
    )
}

/// The arguments of a call that [`covered`] asks to be covered.
spec fn args_covered(q: Asked, c: Call) -> bool {
    forall|i: int|
        0 <= i < c.args@.len() && !(i == 3 && asks_type(c)) ==> (
        #[trigger] c.args@[i] matches Argument::Of(x) && covered(q, x))
}

proof fn lemma_covered_call(q: Asked, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        meaning::own_function(c) is None,
    ensures
        covered(q, e) == (q.group is None && args_covered(q, c) && call_told(q, e, c)),
{
}

proof fn lemma_told_extract(a: Asked, b: Asked, e: Expr, c: Call)
    requires
        alike(a, b),
        blind(a, b),
        e.says == Says::Call(c),
        asks_type(c),
        args_agree(a, b, c),
        args_covered(a, c),
        call_told(a, e, c),
    ensures
        call_told(b, e, c),
{
    lemma_shapes(a, b, e, c);
    lemma_extract_no_window(c.name@);
    lemma_words(a, b);
    lemma_said(a, b);
    let of = values_of(c.args@);
    assert(values_said(a, of.take(3)) =~= values_said(b, of.take(3))) by {
        assert forall|i: int| 0 <= i < 3 implies values_said(a, of.take(3))[i] == values_said(
            b,
            of.take(3),
        )[i] by {
            assert(is_value_at(c, i));
            assert(c.args@[i] matches Argument::Of(v) && of[i] == v);
        }
    }
    assert(types_said(a, of.take(3)) == types_said(b, of.take(3)));
    assert(constants_said(a, of.take(3)) == constants_said(b, of.take(3)));
    assert(!is_chosen(a, c.name@, of)) by {
        reveal(is_chosen);
    }
    assert(!is_reading(a, c));
    assert(calls::typed_by(c.args@) is Some);
}

proof fn lemma_told_values(a: Asked, b: Asked, e: Expr, c: Call)
    requires
        alike(a, b),
        blind(a, b),
        e.says == Says::Call(c),
        !asks_type(c),
        args_agree(a, b, c),
        meaning::arguments(a, e) == meaning::arguments(b, e),
        call_told(a, e, c),
    ensures
        call_told(b, e, c),
{
    lemma_shapes(a, b, e, c);
    let of = values_of(c.args@);
    assert(values_said(a, of) =~= values_said(b, of)) by {
        assert forall|i: int| 0 <= i < of.len() implies values_said(a, of)[i] == values_said(b, of)[i] by {
            assert(is_value_at(c, i));
            assert(c.args@[i] matches Argument::Of(v) && of[i] == v);
        }
    }
    lemma_words(a, b);
    lemma_said(a, b);
    lemma_chosen(a, b, c.name@, of);
    lemma_reading(a, b, c);
    assert(types_said(a, of) == types_said(b, of));
    assert(constants_said(a, of) == constants_said(b, of));
}

proof fn lemma_reading(a: Asked, b: Asked, c: Call)
    requires
        alike(a, b),
    ensures
        is_reading(a, c) == is_reading(b, c),
{
    if c.args@.len() == 1 {
        if let Argument::Of(v) = c.args@[0] {
            lemma_type(a, b, v);
            lemma_constant(a, b, v);
        }
    }
}

/// And is covered of the other row.
proof fn lemma_called_covered(a: Asked, b: Asked, e: Expr, c: Call)
    requires
        alike(a, b),
        blind(a, b),
        e.says == Says::Call(c),
        meaning::own_function(c) is None,
        covered(a, e),
        args_agree(a, b, c),
        !asks_type(c) ==> meaning::arguments(a, e) == meaning::arguments(b, e),
        forall|i: int| #[trigger]
            is_value_at(c, i) ==> (c.args@[i] matches Argument::Of(x) && covered(b, x)),
    ensures
        covered(b, e),
{
    lemma_covered_call(a, e, c);
    lemma_covered_call(b, e, c);
    assert(args_covered(b, c)) by {
        assert forall|i: int| 0 <= i < c.args@.len() && !(i == 3 && asks_type(c)) implies (
        #[trigger] c.args@[i] matches Argument::Of(x) && covered(b, x)) by {
            assert(is_value_at(c, i));
        }
    }
    if asks_type(c) {
        lemma_told_extract(a, b, e, c);
    } else {
        lemma_told_values(a, b, e, c);
    }
}

// ------------------------------------------------------------------ the induction
proof fn lemma_arm_all(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is All,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::All(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies agrees(a, b, #[trigger] of@[i]) && (
            searched_alike(a, b) ==> holds(b, of@[i])) by {
                assert(holds(a, of@[i]));
                lemma_unseen(a, b, of@[i]);
                lemma_type(a, b, of@[i]);
            }
            assert(meaning::tests(a, e) =~= meaning::tests(b, e));
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_any(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Any,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Any(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies agrees(a, b, #[trigger] of@[i]) && (
            searched_alike(a, b) ==> holds(b, of@[i])) by {
                assert(holds(a, of@[i]));
                lemma_unseen(a, b, of@[i]);
                lemma_type(a, b, of@[i]);
            }
            assert(meaning::tests(a, e) =~= meaning::tests(b, e));
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_not(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Not,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Not(call) => {
            if let Argument::Of(of) = call.args@[0] {
                assert(holds(a, of));
                lemma_unseen(a, b, of);
                lemma_type(a, b, of);
                assert(searched_alike(a, b) ==> holds(b, of));
            }
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_comparison(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Compare,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Compare(op, left, right) => {
            lemma_unseen(a, b, *right);
            if !(left.says is Star) {
                lemma_unseen(a, b, *left);
            }
            lemma_compare(a, b, e, op@, *left, *right);
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_between(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Between,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Between(op, of, low, high) => {
            lemma_unseen(a, b, *of);
            lemma_unseen(a, b, *low);
            lemma_unseen(a, b, *high);
            lemma_between(a, b, e, op@, *of, *low, *high);
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_among(a: Asked, b: Asked, e: Expr, op: Text, left: Expr, set: Set)
    requires
        hides(a, b),
        e.says matches Says::Among(o, l, s) && o@ == op && *l == left && s == set,
        covered(a, left),
        type_of(a, left) == Type::Str,
        set_covered(a, op, left, set),
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    lemma_unseen(a, b, left);
    lemma_no_star(a, left);
    assert(set_texts(a, set) is Some || set is Table);
    lemma_in_set(a, b, e, op, left, set);
    lemma_finish(a, b, e);
    if searched_alike(a, b) {
        lemma_in_set_covered(a, b, op, left, set);
        lemma_type(a, b, left);
        lemma_covered_set(b, e, op, left, set);
    }
}

proof fn lemma_arm_chain(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Chain,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Chain(first, rest) => {
            lemma_unseen(a, b, *first);
            assert forall|k: int| 0 <= k < rest@.len() implies meaning::value(
                a,
                (#[trigger] rest@[k]).1,
            ) == meaning::value(b, rest@[k].1) && (searched_alike(a, b) ==> covered(b, rest@[k].1)) by {
                lemma_unseen(a, b, rest@[k].1);
            }
            lemma_chained(a, b, e, *first, rest@);
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_plus(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Plus,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Plus(of) => {
            lemma_unseen(a, b, *of);
            lemma_type(a, b, *of);
            lemma_constant(a, b, *of);
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_minus(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Minus,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Minus(of) => {
            lemma_unseen(a, b, *of);
            lemma_type(a, b, *of);
            lemma_constant(a, b, *of);
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_member(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Member,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Member(of, _) => {
            lemma_unseen(a, b, *of);
            lemma_type(a, b, *of);
            lemma_constant(a, b, *of);
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_index(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Index,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Index(of, index) => {
            lemma_unseen(a, b, *of);
            lemma_unseen(a, b, *index);
            lemma_type(a, b, *of);
            lemma_type(a, b, *index);
            lemma_constant(a, b, *of);
            lemma_constant(a, b, *index);
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_name(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Name,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Name(name) => {
            assert(meaning::outside(a) == meaning::outside(b));
            match found(a.columns, name.text@) {
                Some(ty) => {
                    lemma_read(a, b, name.text@, ty);
                },
                None => match name.stands {
                    Stands::Let(one) => match one.of {
                        Of::Value(value) => {
                            lemma_inside(a, b, inside(a), inside(b));
                            lemma_unseen(inside(a), inside(b), value);
                            lemma_type(inside(a), inside(b), value);
                            lemma_constant(inside(a), inside(b), value);
                        },
                        _ => {},
                    },
                    _ => {},
                },
            }
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_literal(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Literal,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Literal(_) => {
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_dynamic(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Dynamic,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Dynamic(_) => {
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_scalar(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Scalar,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Scalar(_) => {
            assert(meaning::outside(a) == meaning::outside(b));
            lemma_finish(a, b, e);
        },
        _ => {},
    }
}

proof fn lemma_arm_call(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
        e.says is Call,
    ensures
        agrees(a, b, e),
    decreases e, 0nat,
{
    match e.says {
        Says::Call(c) => match meaning::own_function(c) {
            Some(f) => {
                assert(covers_own(a, e));
                assert forall|i: int| 0 <= i < c.args@.len() implies (
                #[trigger] c.args@[i] matches Argument::Of(x) && meaning::value(a, x)
                    == meaning::value(b, x) && (searched_alike(a, b) ==> covered(b, x))) by {
                    if let Argument::Of(x) = c.args@[i] {
                        lemma_unseen(a, b, x);
                    }
                }
                if let Body::Value(v) = f.body {
                    lemma_own(a, b, e, c, f, v);
                    let (x, y) = (entered(a, e), entered(b, e));
                    lemma_inside(a, b, x, y);
                    lemma_unseen(x, y, v);
                    if searched_alike(a, b) {
                        lemma_own_covered(a, b, e, c, f, v);
                    }
                }
                lemma_finish(a, b, e);
            },
            None => {
                assert forall|i: int| #[trigger] is_value_at(c, i) implies (
                c.args@[i] matches Argument::Of(x) && meaning::value(a, x) == meaning::value(b, x) && (
                searched_alike(a, b) ==> covered(b, x))) by {
                    if let Argument::Of(x) = c.args@[i] {
                        lemma_unseen(a, b, x);
                    }
                }
                if c.args@.len() == 1 && meaning::reread(a, c) && calls::is_parse_json(c.name@) {
                    assert(is_value_at(c, 0));
                    if let Argument::Of(t) = c.args@[0] {
                        if let Says::Call(inner) = t.says {
                            if let Argument::Of(x) = inner.args@[0] {
                                assert(covered(a, x)) by {
                                    assert(covered(a, t));
                                    assert(!asks_type(inner));
                                    assert(inner.args@[0] matches Argument::Of(v) && covered(a, v));
                                }
                                lemma_unseen(a, b, x);
                            }
                        }
                    }
                    assert(meaning::parsed_again(a, e) =~= meaning::parsed_again(b, e));
                }
                lemma_called(a, b, e, c);
                lemma_finish(a, b, e);
                if searched_alike(a, b) {
                    lemma_called_covered(a, b, e, c);
                }
            },
        },
        _ => {},
    }
}

/// What an expression means does not depend on a cell of the row that no expression can name.
pub(in crate::kql) proof fn lemma_unseen(a: Asked, b: Asked, e: Expr)
    requires
        hides(a, b),
        covered(a, e),
    ensures
        agrees(a, b, e),
    decreases e, 1nat,
{
    match e.says {
        Says::All(..) => lemma_arm_all(a, b, e),
        Says::Any(..) => lemma_arm_any(a, b, e),
        Says::Not(..) => lemma_arm_not(a, b, e),
        Says::Compare(..) => lemma_arm_comparison(a, b, e),
        Says::Between(..) => lemma_arm_between(a, b, e),
        Says::Among(op, left, set) => {
            lemma_covered_set(a, e, op@, *left, set);
            lemma_arm_among(a, b, e, op@, *left, set);
        },
        Says::Chain(..) => lemma_arm_chain(a, b, e),
        Says::Plus(..) => lemma_arm_plus(a, b, e),
        Says::Minus(..) => lemma_arm_minus(a, b, e),
        Says::Member(..) => lemma_arm_member(a, b, e),
        Says::Index(..) => lemma_arm_index(a, b, e),
        Says::Name(..) => lemma_arm_name(a, b, e),
        Says::Literal(..) => lemma_arm_literal(a, b, e),
        Says::Dynamic(..) => lemma_arm_dynamic(a, b, e),
        Says::Scalar(..) => lemma_arm_scalar(a, b, e),
        Says::Call(..) => lemma_arm_call(a, b, e),
        _ => {},
    }
}

} // verus!
