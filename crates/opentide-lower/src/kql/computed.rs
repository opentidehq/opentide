//! `mv-expand` of a list that the query computes, `mv-expand x = split(a, ",")` (#5243). The
//! lowering sets each list in a column of its own, makes rows of those ([`super::spread`]), and
//! takes the columns away again. What is left is what KQL's meaning allows.
//!
//! Covered is a stage whose lists are all computed and have names, of values that may be no
//! column themselves ([`may_keep`]): set in another column, a list of one in it would be its
//! element.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, each_row};
use opentide_semantics::value::{Record, Text, Value, column, holds, in_order, one, over, with};
use vstd::prelude::*;

use super::abreast::all_without;
use super::beside::{cell, lemma_found_has, lemma_with_cell, lemma_without, without};
use super::cast::{index_apart, names_apart};
use super::cut::{keeps_so_many, lemma_written_count, written_count};
use super::extended::{item_value, lemma_found_set};
use super::frame::covered;
use super::meaning::tables::expanded::{
    as_it_is, elements, expand_at, expand_of, expand_rows, expanded, expanded_columns,
    expanded_row, expands, expansion, is_unnamed, list_name, list_values, listed_columns,
    listed_row, longest, names_once, own_name, placed, rows_expanded, typed_element,
    typed_somewhere, well_listed,
};
use super::meaning::tables::rows::{has_column, picks, row_by_row, set_column, then};
use super::meaning::tables::{after, count_of, on_row};
use super::meaning::values::{
    Rowed, by_box, by_row, converted, either, expressed, filled, filled_at, row_outcome,
};
use super::meaning::{self, Asked, Tabled, found, kept_as, type_of};
use super::spread::{
    covers_expand, held_at, held_row, held_rows, held_table, index_of, limit_of, list_of, name_of,
    values_held,
};
use super::staged::{all_fit, fits_row};
use super::tree::{Argument, Does, Expand, Expr, Gives, Item, Says, Stage, Stands};
use super::types::Type;
use crate::esql::value::doubled;
use crate::told::applied::{lemma_keys, lemma_same_columns, lemma_with_in_order};
use crate::told::outcomes::drafts::unknown_box;
use crate::told::outcomes::{self, Comes};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether an expression may come to a column that has lists, by how it is written: a name, or a
/// call that is given one whose type is `dynamic` or not known. A `split` makes a list of its own,
/// and a member or an element of a `dynamic` is read, whose term is taken as it is.
pub(in crate::kql) open spec fn may_keep(columns: Seq<(Text, Type)>, e: Expr) -> bool
    decreases e,
{
    match e.says {
        Says::Name(n) => !(n.stands is Nothing) || match found(columns, n.text@) {
            Some(ty) => ty == Type::Dyn || ty == Type::Unknown,
            None => true,
        },
        Says::Plus(of) => may_keep(columns, *of),
        Says::Call(c) => {
            ||| !(c.stands is Nothing)
            ||| c.args@.len() == 0
            ||| c.name@ == "column_ifexists"@
            ||| c.name@ == "columnifexists"@
            ||| c.name@ != "split"@ && exists|i: int|
                0 <= i < c.args@.len() && match #[trigger] c.args@[i] {
                    Argument::Of(a) => may_keep(columns, a),
                    _ => true,
                }
        },
        Says::Dynamic(_)
        | Says::Literal(_)
        | Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Between(..)
        | Says::Chain(..)
        | Says::Minus(_)
        | Says::Member(..)
        | Says::Index(..) => false,
        _ => true,
    }
}

/// Whether the elements of a value are texts: those of a `split`.
pub(in crate::kql) open spec fn gives_texts(e: Expr) -> bool {
    e.says matches Says::Call(c) && c.stands is Nothing && c.name@ == "split"@
}

/// Whether a list is such a value.
pub(in crate::kql) open spec fn is_of_texts(of: Item) -> bool {
    of.gives matches Gives::Named(_, Some(e)) && gives_texts(e)
}

/// Whether a list is such a value with a name, and no element that is asked as a type may be a
/// list: a list of one is none of the type (#6022), and the lowering tells one by the list that
/// it keeps beside the elements, which is not proved yet.
pub(in crate::kql) open spec fn is_computed(
    columns: Seq<(Text, Type)>,
    of: (Item, Option<Type>),
) -> bool {
    &&& of.0.gives matches Gives::Named(_, Some(e)) && !may_keep(columns, e)
    &&& of.1 matches Some(to) ==> to == Type::Dyn || (to != Type::Unknown && is_of_texts(of.0))
}

/// Whether the first `n` lists are, no two of one name.
pub(in crate::kql) open spec fn some_computed(
    columns: Seq<(Text, Type)>,
    x: Expand,
    n: nat,
) -> bool {
    &&& forall|k: int| 0 <= k < n ==> is_computed(columns, #[trigger] x.lists@[k])
    &&& forall|j: int, k: int|
        0 <= j < k < n ==> name_of((#[trigger] x.lists@[j]).0) != name_of(
            (#[trigger] x.lists@[k]).0,
        )
}

/// Whether the lowering sets each list in a column of its own first.
pub(in crate::kql) open spec fn are_computed(columns: Seq<(Text, Type)>, x: Expand) -> bool {
    &&& !x.copied
    &&& !x.as_arrays
    &&& x.limit is Some ==> keeps_so_many(x.limit)
    &&& x.lists@.len() > 0
    &&& some_computed(columns, x, x.lists@.len())
}

/// The name of that column, of the list with this name.
pub(in crate::kql) open spec fn as_list(name: Text) -> Text {
    "list::"@ + name
}

/// The name of the column of a list of the stage.
pub(in crate::kql) open spec fn hides_as(x: Expand, k: int) -> Text {
    as_list(name_of(x.lists@[k].0))
}

/// The names of all of them.
pub(in crate::kql) open spec fn all_hidden(x: Expand) -> Seq<Text> {
    Seq::new(x.lists@.len(), |k: int| hides_as(x, k))
}

/// The value of a list.
pub(in crate::kql) open spec fn list_value(x: Expand, k: int) -> Expr {
    item_value(x.lists@[k].0)
}

/// Whether the values of the lists are covered at a row, and each is a `dynamic`. Of several, none
/// leaves out its row alone: nobody says what comes of such a one beside another that stops the
/// query.
pub(in crate::kql) open spec fn values_covered(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
) -> bool {
    forall|k: int|
        0 <= k < x.lists@.len() ==> {
            let e = item_value((#[trigger] x.lists@[k]).0);
            &&& covered(on_row(q, t, row), e)
            &&& type_of(on_row(q, t, row), e) == Type::Dyn
            &&& x.lists@.len() > 1 ==> !meaning::value(on_row(q, t, row), e)(
                Err::<Value, Stop>(Stop::Row),
            )
        }
}

/// Whether the values of the lists may come to these at a row.
pub(in crate::kql) open spec fn lists_come(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    vs: Seq<Fate<Value>>,
) -> bool {
    &&& vs.len() == x.lists@.len()
    &&& forall|k: int|
        0 <= k < vs.len() ==> meaning::value(on_row(q, t, row), list_value(x, k))(#[trigger] vs[k])
}

/// The columns of the lists, each with its value.
pub(in crate::kql) open spec fn hidden_cells(x: Expand, values: Seq<Value>) -> Record {
    Seq::new(x.lists@.len(), |k: int| (hides_as(x, k), values[k]))
}

/// A row with them, or the first stop among the values.
pub(in crate::kql) open spec fn with_lists(x: Expand, row: Record, vs: Seq<Fate<Value>>) -> Fate<
    Seq<Record>,
> {
    match outcomes::in_order(vs) {
        Err(stop) => Err(stop),
        Ok(values) => Ok(seq![over(row, hidden_cells(x, values))]),
    }
}

/// Whether a row may come to this once its lists are set.
pub(in crate::kql) open spec fn listed_so(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    g: Fate<Seq<Record>>,
) -> bool {
    exists|vs: Seq<Fate<Value>>| #[trigger]
        lists_come(q, t, x, row, vs) && g == with_lists(x, row, vs)
}

/// The same of the row with this number.
pub(in crate::kql) open spec fn listed_at(
    q: Asked,
    t: Tabled,
    x: Expand,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool {
    |i: int, g: Fate<Seq<Record>>| listed_so(q, t, x, rows[i], g)
}

/// The rows that fit a table.
pub(in crate::kql) open spec fn fitting(q: Asked, t: Tabled) -> spec_fn(Fate<Seq<Record>>) -> bool {
    |f: Fate<Seq<Record>>| (t.may)(f) && (f matches Ok(rows) ==> all_fit(q, t, rows))
}

/// Its columns with the first `k` lists'.
pub(in crate::kql) open spec fn hidden_columns(
    columns: Seq<(Text, Type)>,
    x: Expand,
    k: nat,
) -> Seq<(Text, Type)>
    decreases k,
{
    if k == 0 {
        columns
    } else {
        set_column(hidden_columns(columns, x, (k - 1) as nat), hides_as(x, k - 1), Type::Dyn)
    }
}

/// The table with a column for each list.
pub(in crate::kql) open spec fn listed_table(q: Asked, t: Tabled, x: Expand) -> Tabled {
    Tabled {
        columns: hidden_columns(t.columns, x, x.lists@.len()),
        may: then(
            fitting(q, t),
            |rows: Seq<Record>| row_by_row(rows.len(), listed_at(q, t, x, rows)),
        ),
        ..t
    }
}

/// Whether a stage reads those columns where another computes its lists, and does as that else.
pub(in crate::kql) open spec fn reads_hidden(x: Expand, y: Expand) -> bool {
    &&& y.lists@.len() == x.lists@.len()
    &&& y.copied == x.copied
    &&& y.as_arrays == x.as_arrays
    &&& index_of(y) == index_of(x)
    &&& x.limit is Some == y.limit is Some
    &&& y.limit is Some ==> keeps_so_many(y.limit)
    &&& limit_of(y) == limit_of(x)
    &&& forall|k: int|
        0 <= k < y.lists@.len() ==> {
            let of = #[trigger] y.lists@[k];
            of.1 == x.lists@[k].1 && of.0.gives is Named && name_of(of.0) == name_of(x.lists@[k].0)
                && list_of(of.0) == Some(hides_as(x, k))
        }
}

/// Whether the names under which the lowering does this are nobody else's.
pub(in crate::kql) open spec fn lists_apart(t: Tabled, x: Expand) -> bool {
    &&& forall|k: int| 0 <= k < x.lists@.len() ==> !has_column(t.columns, #[trigger] hides_as(x, k))
    &&& forall|j: int, k: int|
        0 <= j < x.lists@.len() && 0 <= k < x.lists@.len() ==> name_of((#[trigger] x.lists@[j]).0)
            != #[trigger] hides_as(x, k)
}

/// Whether a row has none of them.
pub(in crate::kql) open spec fn holds_none(x: Expand, row: Record) -> bool {
    forall|k: int| 0 <= k < x.lists@.len() ==> !holds(row, #[trigger] hides_as(x, k))
}

/// Whether an element may come to this as a type.
pub(in crate::kql) open spec fn goes_as(
    q: Asked,
    t: Tabled,
    to: Type,
    el: Value,
    v: Value,
) -> bool {
    typed_somewhere(q, t, to, el)(Ok(v))
}

/// Whether each element may come to something as the type that it is asked as: none always stops
/// the query.
pub(in crate::kql) open spec fn casts_go(q: Asked, t: Tabled, x: Expand) -> bool {
    forall|k: int, el: Value|
        #![trigger x.lists@[k], as_it_is(el)]
        0 <= k < x.lists@.len() && x.lists@[k].1 is Some ==> exists|v: Value| #[trigger]
            goes_as(q, t, x.lists@[k].1->0, el, v)
}

/// Whether the proof covers an `mv-expand` of computed lists of a table. What is asked of a
/// stage over columns is asked of the lists once they are in some.
pub(in crate::kql) open spec fn covers_computed(q: Asked, t: Tabled, x: Expand) -> bool {
    &&& are_computed(t.columns, x)
    &&& lists_apart(t, x)
    &&& casts_go(q, t, x)
    &&& exists|row: Record| #[trigger] fits_row(q, t, row) && values_covered(q, t, x, row)
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> values_covered(q, t, x, #[trigger] rows[i]) && holds_none(x, rows[i])
    &&& forall|y: Expand| #[trigger]
        reads_hidden(x, y) ==> covers_expand(q, listed_table(q, t, x), y)
}

// ------------------------------------------------------------------ the names
/// Computed lists, no two of one name, have each a name of its own.
pub(in crate::kql) proof fn lemma_computed_once(
    columns: Seq<(Text, Type)>,
    there: Seq<(Text, Type)>,
    x: Expand,
)
    requires
        some_computed(columns, x, x.lists@.len()),
    ensures
        names_once(there, x),
{
    reveal(names_once);
    assert forall|k: int| 0 <= k < x.lists@.len() implies !is_unnamed(
        there,
        (#[trigger] x.lists@[k]).0,
    ) && own_name(there, x.lists@[k].0) == Some(name_of(x.lists@[k].0)) by {
        assert(is_computed(columns, x.lists@[k]));
    }
}

/// A module has such a name as it is, and two are one only where the lists' are.
pub(in crate::kql) proof fn lemma_as_list(a: Text, b: Text)
    ensures
        doubled(as_list(a)) == as_list(a),
        as_list(a) == as_list(b) ==> a == b,
{
    reveal_strlit("list::");
    assert(as_list(a)[0] == 'l');
    assert(as_list(a).subrange(6, as_list(a).len() as int) =~= a);
    assert(as_list(b).subrange(6, as_list(b).len() as int) =~= b);
}

/// Two records in order that have the same under each name are one.
pub(in crate::kql) proof fn lemma_same_cells(a: Record, b: Record)
    requires
        in_order(a),
        in_order(b),
        forall|c: Text| #[trigger] cell(a, c) == cell(b, c),
    ensures
        a == b,
{
    assert forall|c: Text| #[trigger]
        as_map(a).contains_key(c) == as_map(b).contains_key(c) && (as_map(a).contains_key(c)
            ==> as_map(a)[c] == as_map(b)[c]) by {
        lemma_keys(a, c);
        lemma_keys(b, c);
        assert(cell(a, c) == cell(b, c));
    }
    assert(as_map(a) =~= as_map(b));
    lemma_same_columns(a, b);
}

/// What a row has with the first `k` lists set.
proof fn lemma_cells(x: Expand, row: Record, values: Seq<Value>, k: nat)
    requires
        in_order(row),
        k <= x.lists@.len(),
        forall|i: int, j: int|
            0 <= i < j < x.lists@.len() ==> name_of((#[trigger] x.lists@[i]).0) != name_of(
                (#[trigger] x.lists@[j]).0,
            ),
    ensures
        in_order(over(row, hidden_cells(x, values).take(k as int))),
        forall|i: int|
            0 <= i < k ==> cell(
                over(row, hidden_cells(x, values).take(k as int)),
                #[trigger] hides_as(x, i),
            ) == (true, values[i]),
        forall|c: Text|
            !all_hidden(x).contains(c) ==> #[trigger] cell(
                over(row, hidden_cells(x, values).take(k as int)),
                c,
            ) == cell(row, c),
    decreases k,
{
    let set = hidden_cells(x, values).take(k as int);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_cells(x, row, values, m);
        let less = hidden_cells(x, values).take(m as int);
        assert(set.drop_last() =~= less);
        let (name, v) = (hides_as(x, m as int), values[m as int]);
        assert(set.last() == (name, v));
        let before = over(row, less);
        assert(over(row, set) == with(before, name, v));
        lemma_with_in_order(before, name, v);
        assert(all_hidden(x)[m as int] == name);
        assert forall|i: int| 0 <= i < k implies cell(over(row, set), #[trigger] hides_as(x, i))
            == (true, values[i]) by {
            lemma_with_cell(before, name, v, hides_as(x, i));
            if i < m {
                lemma_as_list(name_of(x.lists@[i].0), name_of(x.lists@[m as int].0));
            }
        }
        assert forall|c: Text| !all_hidden(x).contains(c) implies #[trigger] cell(over(row, set), c)
            == cell(row, c) by {
            lemma_with_cell(before, name, v, c);
        }
    } else {
        assert(set =~= Seq::empty());
    }
}

/// What the columns find with the first `k` lists'.
proof fn lemma_hidden_found(columns: Seq<(Text, Type)>, x: Expand, k: nat, c: Text)
    requires
        k <= x.lists@.len(),
    ensures
        found(hidden_columns(columns, x, k), c) == if exists|i: int|
            0 <= i < k && #[trigger] hides_as(x, i) == c {
            Some(Type::Dyn)
        } else {
            found(columns, c)
        },
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_hidden_found(columns, x, m, c);
        lemma_found_set(hidden_columns(columns, x, m), hides_as(x, m as int), Type::Dyn, c);
        assert(hides_as(x, m as int) == hides_as(x, k - 1));
        if exists|i: int| 0 <= i < m && #[trigger] hides_as(x, i) == c {
            let i = choose|i: int| 0 <= i < m && #[trigger] hides_as(x, i) == c;
            assert(0 <= i < k && hides_as(x, i) == c);
        }
    }
}

// ------------------------------------------------------------------ one row
/// Whether two rows are the same but for the lists' columns, which the second has not.
spec fn but_lists(x: Expand, a: Record, b: Record) -> bool {
    &&& in_order(a)
    &&& in_order(b)
    &&& forall|c: Text| #[trigger]
        cell(b, c) == if all_hidden(x).contains(c) {
            (false, Value::Missing)
        } else {
            cell(a, c)
        }
}

/// They stay so when both get a column of another name.
proof fn lemma_but_lists(x: Expand, a: Record, b: Record, name: Text, v: Value)
    requires
        but_lists(x, a, b),
        !all_hidden(x).contains(name),
    ensures
        but_lists(x, with(a, name, v), with(b, name, v)),
{
    lemma_with_in_order(a, name, v);
    lemma_with_in_order(b, name, v);
    assert forall|c: Text| #[trigger]
        cell(with(b, name, v), c) == if all_hidden(x).contains(c) {
            (false, Value::Missing)
        } else {
            cell(with(a, name, v), c)
        } by {
        lemma_with_cell(a, name, v, c);
        lemma_with_cell(b, name, v, c);
        assert(cell(b, c) == cell(b, c));
    }
}

/// The second is the first without them.
proof fn lemma_is_without(x: Expand, a: Record, b: Record)
    requires
        but_lists(x, a, b),
    ensures
        without(a, all_hidden(x)) == b,
{
    lemma_without(a, all_hidden(x));
    lemma_same_cells(without(a, all_hidden(x)), b);
}

/// The stage over the columns and the one over the values, with all that is asked of them.
spec fn beside_it(q: Asked, t: Tabled, x: Expand, y: Expand) -> bool {
    &&& are_computed(t.columns, x)
    &&& lists_apart(t, x)
    &&& t.stored == Map::<Text, Text>::empty()
    &&& reads_hidden(x, y)
    &&& covers_expand(q, listed_table(q, t, x), y)
}

/// The names of the two.
proof fn lemma_beside_it(q: Asked, t: Tabled, x: Expand, y: Expand)
    requires
        beside_it(q, t, x, y),
    ensures
        well_listed(t, x),
        names_apart(t, x),
        names_apart(listed_table(q, t, x), y),
        index_apart(x),
        index_apart(y),
        forall|k: int|
            0 <= k < x.lists@.len() ==> !all_hidden(x).contains(
                name_of((#[trigger] x.lists@[k]).0),
            ),
        x.index matches Some(index) ==> !all_hidden(x).contains(index@),
{
    let u = listed_table(q, t, x);
    super::spread::lemma_apart(u, y);
    assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(t, (#[trigger] x.lists@[k]).0)
        == Some(name_of(x.lists@[k].0)) && doubled(name_of(x.lists@[k].0)) == name_of(x.lists@[k].0)
        && !all_hidden(x).contains(name_of(x.lists@[k].0)) && is_computed(
        t.columns,
        x.lists@[k],
    ) by {
        assert(is_computed(t.columns, x.lists@[k]));
        assert(name_of(y.lists@[k].0) == name_of(x.lists@[k].0));
        if all_hidden(x).contains(name_of(x.lists@[k].0)) {
            let i = choose|i: int|
                0 <= i < all_hidden(x).len() && #[trigger] all_hidden(x)[i] == name_of(
                    x.lists@[k].0,
                );
            assert(hides_as(x, i) == name_of(x.lists@[k].0));
        }
    }
    if let Some(index) = x.index {
        assert(y.index->0@ == index@);
        assert forall|k: int| 0 <= k < x.lists@.len() implies name_of((#[trigger] x.lists@[k]).0)
            != index@ by {
            assert(name_of(y.lists@[k].0) != index@);
        }
        if all_hidden(x).contains(index@) {
            let i = choose|i: int|
                0 <= i < all_hidden(x).len() && #[trigger] all_hidden(x)[i] == index@;
            assert(hides_as(x, i) == index@);
            lemma_hidden_found(t.columns, x, x.lists@.len(), index@);
            lemma_found_has(u.columns, index@);
        }
    }
}

/// The elements are set in both rows alike.
proof fn lemma_listed_alike(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    a: Record,
    b: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
)
    requires
        beside_it(q, t, x, y),
        but_lists(x, a, b),
        k <= x.lists@.len(),
    ensures
        but_lists(
            x,
            listed_row(listed_table(q, t, x), y, a, cs, j, k),
            listed_row(t, x, b, cs, j, k),
        ),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_listed_alike(q, t, x, y, a, b, cs, j, m);
        lemma_beside_it(q, t, x, y);
        let u = listed_table(q, t, x);
        let name = name_of(x.lists@[m as int].0);
        let v = cs[m as int][j]->Ok_0;
        assert(name_of(y.lists@[m as int].0) == name);
        assert(listed_row(t, x, b, cs, j, k) == with(listed_row(t, x, b, cs, j, m), name, v));
        assert(listed_row(u, y, a, cs, j, k) == with(listed_row(u, y, a, cs, j, m), name, v));
        lemma_but_lists(x, listed_row(u, y, a, cs, j, m), listed_row(t, x, b, cs, j, m), name, v);
    }
}

/// And so is the number of each.
proof fn lemma_row_alike(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    a: Record,
    b: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
)
    requires
        beside_it(q, t, x, y),
        but_lists(x, a, b),
    ensures
        without(expanded_row(listed_table(q, t, x), y, a, cs, j, x.lists@.len()), all_hidden(x))
            == expanded_row(t, x, b, cs, j, x.lists@.len()),
{
    let n = x.lists@.len();
    let u = listed_table(q, t, x);
    lemma_listed_alike(q, t, x, y, a, b, cs, j, n);
    lemma_beside_it(q, t, x, y);
    let (c, d) = (listed_row(u, y, a, cs, j, n), listed_row(t, x, b, cs, j, n));
    if let Some(index) = x.index {
        lemma_but_lists(x, c, d, index@, Value::Int(j));
        lemma_is_without(x, with(c, index@, Value::Int(j)), with(d, index@, Value::Int(j)));
    } else {
        lemma_is_without(x, c, d);
    }
}

// ------------------------------------------------------------------ what an element is as a type
/// A row of the profile reads nothing of the columns.
proof fn lemma_expressed_alike(a: Asked, b: Asked, row: Rowed, args: Seq<Comes>, f: Fate<Value>)
    requires
        b == (Asked { columns: b.columns, ..a }),
        expressed(a, row, args)(f),
    ensures
        expressed(b, row, args)(f),
{
    let (r, w, at, given, j) = choose|
        r: Record,
        w: opentide_semantics::meaning::World,
        at: opentide_semantics::env::Scope,
        given: Seq<crate::fill::Given>,
        j: opentide_semantics::json::Json,
    | #[trigger]
        filled_at(a, r, row.template->0, row.absent, args, w, at, given, j) && row_outcome(
            row.test,
            w,
            at,
            j,
            f,
        );
    assert(filled_at(b, r, row.template->0, row.absent, args, w, at, given, j));
}

/// What a string may be grows with what it is made of.
proof fn lemma_no_text_grows(a: Comes, b: Comes)
    requires
        forall|f: Fate<Value>| #[trigger] a(f) ==> b(f),
    ensures
        forall|f: Fate<Value>| #[trigger]
            meaning::values::or_no_text(a)(f) ==> meaning::values::or_no_text(b)(f),
{
}

/// The same of a row with what stands beside it.
proof fn lemma_by_row_alike(a: Asked, b: Asked, kind: Text, name: Text, args: Seq<Comes>)
    requires
        b == (Asked { columns: b.columns, ..a }),
    ensures
        forall|f: Fate<Value>| #[trigger]
            by_row(a, kind, name, args)(f) ==> by_row(b, kind, name, args)(f),
{
    assert forall|f: Fate<Value>| #[trigger] by_row(a, kind, name, args)(f) implies by_row(
        b,
        kind,
        name,
        args,
    )(f) by {
        if let Some(row) = meaning::values::row_for(a.rows, kind, name, args.len()) {
            let made = |q: Asked|
                if row.template is Some {
                    either(expressed(q, row, args), by_box(q, name, args))
                } else {
                    by_box(q, name, args)
                };
            assert forall|g: Fate<Value>| #[trigger] expressed(a, row, args)(g) implies expressed(
                b,
                row,
                args,
            )(g) by {
                lemma_expressed_alike(a, b, row, args, g);
            }
            assert forall|g: Fate<Value>| #[trigger] by_box(a, name, args)(g) implies by_box(
                b,
                name,
                args,
            )(g) by {
                let terms = choose|terms: Seq<Comes>| #[trigger]
                    unknown_box(a.env, name, terms)(g) && terms.len() == args.len() && forall|
                        i: int,
                    |
                        0 <= i < args.len() ==> meaning::values::passed_on(
                            args[i],
                            #[trigger] terms[i],
                        );
                assert(unknown_box(b.env, name, terms)(g));
            }
            lemma_no_text_grows(made(a), made(b));
        }
    }
}

/// An element is the same as a type, whatever columns there are beside it.
proof fn lemma_typed_alike(q: Asked, t: Tabled, u: Tabled, to: Type, el: Value, f: Fate<Value>)
    requires
        u == (Tabled { columns: u.columns, may: u.may, ..t }),
        typed_somewhere(q, u, to, el)(f),
    ensures
        typed_somewhere(q, t, to, el)(f),
{
    let row = choose|row: Record| #[trigger] typed_element(on_row(q, u, row), to, el)(f);
    let (a, b) = (on_row(q, u, row), on_row(q, t, row));
    assert(b == (Asked { columns: b.columns, ..a }));
    assert forall|name: Text, args: Seq<Comes>, g: Fate<Value>| #[trigger]
        by_row(a, "conversion"@, name, args)(g) implies by_row(b, "conversion"@, name, args)(g) by {
        lemma_by_row_alike(a, b, "conversion"@, name, args);
    }
    assert(typed_element(b, to, el)(f));
}

// ------------------------------------------------------------------ what a row expands to
/// What the stage over the columns makes of a row with its lists, the stage makes of the row.
proof fn lemma_one_computed(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    y: Expand,
    row: Record,
    vs: Seq<Fate<Value>>,
    values: Seq<Value>,
    g: Fate<Seq<Record>>,
)
    requires
        s.is == Does::Expand(x),
        placed(t, x, true) == x,
        beside_it(q, t, x, y),
        in_order(row),
        holds_none(x, row),
        lists_come(q, t, x, row, vs),
        outcomes::in_order(vs) == Ok::<Seq<Value>, Stop>(values),
        held_row(q, listed_table(q, t, x), y, over(row, hidden_cells(x, values)), g),
    ensures
        expands(q, t, s, row, super::hidden::dropped_all(all_hidden(x), g)),
{
    let n = x.lists@.len();
    let u = listed_table(q, t, x);
    let gone = all_hidden(x);
    let more = over(row, hidden_cells(x, values));
    lemma_beside_it(q, t, x, y);
    lemma_cells(x, row, values, n);
    assert(hidden_cells(x, values).take(n as int) =~= hidden_cells(x, values));
    lemma_all_come(vs, values);
    assert(but_lists(x, more, row)) by {
        assert forall|c: Text| #[trigger]
            cell(row, c) == if gone.contains(c) {
                (false, Value::Missing)
            } else {
                cell(more, c)
            } by {
            if gone.contains(c) {
                let i = choose|i: int| 0 <= i < gone.len() && #[trigger] gone[i] == c;
                assert(hides_as(x, i) == c);
            }
            assert(cell(more, c) == cell(more, c));
        }
    }
    assert(values_held(y, more) =~= vs) by {
        reveal(column);
        assert forall|k: int| 0 <= k < n implies #[trigger] values_held(y, more)[k] == vs[k] by {
            assert(list_of(y.lists@[k].0) == Some(hides_as(x, k)));
            lemma_as_list(name_of(x.lists@[k].0), name_of(x.lists@[k].0));
            assert(cell(more, hides_as(x, k)) == (true, values[k]));
        }
    }
    let cs = choose|cs: Seq<Seq<Fate<Value>>>| #[trigger]
        expansion(q, u, y, more, values_held(y, more), cs, g);
    let (a, b) = (rows_expanded(u, y, more, cs, n), rows_expanded(t, x, row, cs, n));
    assert forall|j: int| #[trigger] b(j) == super::hidden::dropped_all(gone, a(j)) by {
        lemma_row_alike(q, t, x, y, more, row, cs, j);
        if a(j) is Ok {
            assert(all_without(a(j)->Ok_0, gone) =~= seq![expanded_row(t, x, row, cs, j, n)]);
        }
    }
    let lists = Seq::new(n, |k: int| elements(vs[k]->Ok_0, x.as_arrays));
    lemma_same_count(q, t, x, y);
    let many = longest(lists, count_of(after(q, t), x.limit));
    super::hidden::lemma_dropped_each(gone, many, a, b);
    assert forall|k: int| 0 <= k < n implies (#[trigger] cs[k]).len() == many && forall|j: int|
        0 <= j < many ==> {
            let el = if j < lists[k].len() {
                lists[k][j]
            } else {
                Value::Missing
            };
            match x.lists@[k].1 {
                Some(to) => typed_somewhere(q, t, to, el)(#[trigger] cs[k][j]),
                None => as_it_is(el)(cs[k][j]),
            }
        } by {
        assert(y.lists@[k].1 == x.lists@[k].1);
        assert forall|j: int| 0 <= j < many implies {
            let el = if j < lists[k].len() {
                lists[k][j]
            } else {
                Value::Missing
            };
            match x.lists@[k].1 {
                Some(to) => typed_somewhere(q, t, to, el)(#[trigger] cs[k][j]),
                None => as_it_is(el)(cs[k][j]),
            }
        } by {
            let el = if j < lists[k].len() {
                lists[k][j]
            } else {
                Value::Missing
            };
            if let Some(to) = x.lists@[k].1 {
                lemma_typed_alike(q, t, u, to, el, cs[k][j]);
            }
        }
    }
    assert(expansion(q, t, x, row, vs, cs, super::hidden::dropped_all(gone, g)));
    lemma_so_expands(q, t, s, x, row, vs, cs, super::hidden::dropped_all(gone, g));
}

/// The limit of the two is the same count.
proof fn lemma_same_count(q: Asked, t: Tabled, x: Expand, y: Expand)
    requires
        reads_hidden(x, y),
        x.limit is Some ==> keeps_so_many(x.limit),
    ensures
        count_of(after(q, listed_table(q, t, x)), y.limit) == count_of(after(q, t), x.limit),
{
    if let (Some(a), Some(b)) = (x.limit, y.limit) {
        lemma_written_count(after(q, t), a);
        lemma_written_count(after(q, listed_table(q, t, x)), b);
        assert(written_count(a)->0 == written_count(b)->0);
    }
}

/// Values that all come are those.
proof fn lemma_all_come(vs: Seq<Fate<Value>>, values: Seq<Value>)
    requires
        outcomes::in_order(vs) == Ok::<Seq<Value>, Stop>(values),
    ensures
        values.len() == vs.len(),
        forall|k: int| 0 <= k < vs.len() ==> #[trigger] vs[k] == Ok::<Value, Stop>(values[k]),
{
    let at = |i: int| vs[i];
    crate::told::lemma_each(vs.len(), at);
    assert(outcomes::in_order(vs) == opentide_semantics::env::each(vs.len(), at));
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] vs[k] == Ok::<Value, Stop>(
        values[k],
    ) by {
        assert(at(k) == Ok::<Value, Stop>(values[k]));
    }
}

/// The values of the lists are those that the stage asks for.
proof fn lemma_so_expands(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    row: Record,
    vs: Seq<Fate<Value>>,
    cs: Seq<Seq<Fate<Value>>>,
    g: Fate<Seq<Record>>,
)
    requires
        s.is == Does::Expand(x),
        placed(t, x, true) == x,
        are_computed(t.columns, x),
        lists_come(q, t, x, row, vs),
        expansion(q, t, x, row, vs, cs, g),
    ensures
        expands(q, t, s, row, g),
{
    assert forall|k: int| 0 <= k < x.lists@.len() implies match x.lists@[k].0.gives {
        Gives::Named(_, Some(e)) => meaning::value(on_row(q, t, row), e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => meaning::value(on_row(q, t, row), e)(#[trigger] vs[k]),
        _ => false,
    } by {
        assert(is_computed(t.columns, x.lists@[k]));
        assert(meaning::value(on_row(q, t, row), list_value(x, k))(vs[k]));
    }
    super::spread::lemma_expands(q, t, s, row, vs, cs, g);
}

/// Where a list stops, so does the row; and where all come, the stage may make something of them.
proof fn lemma_some_outcome(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    row: Record,
    vs: Seq<Fate<Value>>,
) -> (g: Fate<Seq<Record>>)
    requires
        s.is == Does::Expand(x),
        placed(t, x, true) == x,
        are_computed(t.columns, x),
        casts_go(q, t, x),
        values_covered(q, t, x, row),
        lists_come(q, t, x, row, vs),
    ensures
        expands(q, t, s, row, g),
        outcomes::in_order(vs) is Ok ==> g is Ok,
        outcomes::in_order(vs) matches Err(stop) ==> g == Err::<Seq<Record>, Stop>(stop),
{
    let n = x.lists@.len();
    match outcomes::in_order(vs) {
        Err(stop) => {
            assert forall|k: int| vs.len() > 1 && 0 <= k < vs.len() implies #[trigger] vs[k]
                != Err::<Value, Stop>(Stop::Row) by {
                assert(x.lists@[k] == x.lists@[k]);
                assert(meaning::value(on_row(q, t, row), list_value(x, k))(vs[k]));
            }
            let k = lemma_first_stop(vs, stop);
            let cs = Seq::new(n, |k: int| Seq::<Fate<Value>>::empty());
            let g = Err::<Seq<Record>, Stop>(stop);
            assert(vs[k] is Err);
            assert(expansion(q, t, x, row, vs, cs, g));
            lemma_so_expands(q, t, s, x, row, vs, cs, g);
            g
        },
        Ok(values) => {
            lemma_all_come(vs, values);
            let lists = Seq::new(n, |k: int| elements(vs[k]->Ok_0, x.as_arrays));
            let many = longest(lists, count_of(after(q, t), x.limit));
            let el = |k: int, j: int|
                if j < lists[k].len() {
                    lists[k][j]
                } else {
                    Value::Missing
                };
            let as_asked = |k: int, j: int|
                match x.lists@[k].1 {
                    Some(to) => Ok::<Value, Stop>(
                        choose|v: Value| #[trigger] goes_as(q, t, to, el(k, j), v),
                    ),
                    None => Ok::<Value, Stop>(el(k, j)),
                };
            let cs = Seq::new(n, |k: int| Seq::new(many, |j: int| as_asked(k, j)));
            assert forall|k: int| 0 <= k < n implies (#[trigger] cs[k]).len() == many && forall|
                j: int,
            |
                0 <= j < many ==> {
                    let el = if j < lists[k].len() {
                        lists[k][j]
                    } else {
                        Value::Missing
                    };
                    match x.lists@[k].1 {
                        Some(to) => typed_somewhere(q, t, to, el)(#[trigger] cs[k][j]),
                        None => as_it_is(el)(cs[k][j]),
                    }
                } by {
                assert forall|j: int| 0 <= j < many implies {
                    let el = if j < lists[k].len() {
                        lists[k][j]
                    } else {
                        Value::Missing
                    };
                    match x.lists@[k].1 {
                        Some(to) => typed_somewhere(q, t, to, el)(#[trigger] cs[k][j]),
                        None => as_it_is(el)(cs[k][j]),
                    }
                } by {
                    assert(cs[k][j] == as_asked(k, j));
                    let one = el(k, j);
                    if let Some(to) = x.lists@[k].1 {
                        let go = as_it_is(one);
                        assert(exists|v: Value| #[trigger] goes_as(q, t, to, one, v));
                    }
                }
            }
            let h = rows_expanded(t, x, row, cs, n);
            assert forall|j: int| 0 <= j < many implies (#[trigger] h(j)) is Ok by {
                let here = super::meaning::tables::expanded::cells_at(cs, j, n);
                let at = |i: int| here[i];
                assert forall|k: int| 0 <= k < n implies (#[trigger] at(k)) is Ok by {
                    assert(cs[k][j] == as_asked(k, j));
                }
                crate::told::lemma_each(n, at);
                assert(outcomes::in_order(here) == opentide_semantics::env::each(n, at));
            }
            lemma_rows_come(many, h);
            let g = each_row(many, h);
            assert(expansion(q, t, x, row, vs, cs, g));
            lemma_so_expands(q, t, s, x, row, vs, cs, g);
            g
        },
    }
}

/// The first value that stops.
proof fn lemma_first_stop(vs: Seq<Fate<Value>>, stop: Stop) -> (k: int)
    requires
        outcomes::in_order(vs) == Err::<Seq<Value>, Stop>(stop),
        vs.len() > 1 ==> forall|k: int|
            0 <= k < vs.len() ==> #[trigger] vs[k] != Err::<Value, Stop>(Stop::Row),
    ensures
        0 <= k < vs.len(),
        vs[k] == Err::<Value, Stop>(stop),
        forall|j: int| 0 <= j < k ==> (#[trigger] vs[j]) is Ok,
{
    let at = |i: int| vs[i];
    assert(outcomes::in_order(vs) == opentide_semantics::env::each(vs.len(), at));
    if vs.len() > 1 {
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] at(i) != Err::<Value, Stop>(
            Stop::Row,
        ) by {
            assert(vs[i] == at(i));
        }
    }
    let k = lemma_first_each(vs.len(), at, stop);
    assert forall|j: int| 0 <= j < k implies (#[trigger] vs[j]) is Ok by {
        assert(at(j) is Ok);
    }
    assert(at(k) == Err::<Value, Stop>(stop));
    k
}

/// The same of values that a function gives.
proof fn lemma_first_each(n: nat, f: spec_fn(int) -> Fate<Value>, stop: Stop) -> (k: int)
    requires
        opentide_semantics::env::each(n, f) == Err::<Seq<Value>, Stop>(stop),
        n > 1 ==> forall|i: int| 0 <= i < n ==> #[trigger] f(i) != Err::<Value, Stop>(Stop::Row),
    ensures
        0 <= k < n,
        f(k) == Err::<Value, Stop>(stop),
        forall|j: int| 0 <= j < k ==> (#[trigger] f(j)) is Ok,
    decreases n,
{
    if n == 0 {
        0
    } else if let Err(before) = opentide_semantics::env::each((n - 1) as nat, f) {
        let k = lemma_first_each((n - 1) as nat, f, before);
        assert(f(k) != Err::<Value, Stop>(Stop::Row));
        k
    } else {
        crate::told::lemma_each((n - 1) as nat, f);
        let of = opentide_semantics::env::each((n - 1) as nat, f)->Ok_0;
        assert forall|j: int| 0 <= j < n - 1 implies (#[trigger] f(j)) is Ok by {
            assert(f(j) == Ok::<Value, Stop>(of[j]));
        }
        n - 1
    }
}

/// Rows that all come do so in turn.
proof fn lemma_rows_come(n: nat, f: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) is Ok,
    ensures
        each_row(n, f) is Ok,
    decreases n,
{
    if n > 0 {
        lemma_rows_come((n - 1) as nat, f);
        assert(f(n - 1) is Ok);
    }
}

/// Where each of some rows stops as another does, all of them do.
pub(in crate::kql) proof fn lemma_same_stop(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int|
            0 <= i < n ==> match f(i) {
                Ok(_) => (#[trigger] g(i)) is Ok,
                Err(stop) => g(i) == Err::<Seq<Record>, Stop>(stop),
            },
    ensures
        each_row(n, f) is Ok == each_row(n, g) is Ok,
        each_row(n, f) matches Err(stop) ==> each_row(n, g) == Err::<Seq<Record>, Stop>(stop),
    decreases n,
{
    if n > 0 {
        lemma_same_stop((n - 1) as nat, f, g);
        assert(match f(n - 1) {
            Ok(_) => g(n - 1) is Ok,
            Err(stop) => g(n - 1) == Err::<Seq<Record>, Stop>(stop),
        });
    }
}

/// Whether a row was left out, or gives the one that has its place among the others.
pub(in crate::kql) open spec fn comes_as(
    f: spec_fn(int) -> Fate<Seq<Record>>,
    all: Seq<Record>,
    i: int,
) -> bool {
    ||| f(i) == Err::<Seq<Record>, Stop>(Stop::Row)
    ||| 0 <= came(f, i) < all.len() && f(i) == Ok::<Seq<Record>, Stop>(seq![all[came(f, i)]])
}

/// It does so still with more rows after it.
proof fn lemma_comes_still(
    f: spec_fn(int) -> Fate<Seq<Record>>,
    before: Seq<Record>,
    more: Seq<Record>,
    i: int,
)
    requires
        comes_as(f, before, i),
    ensures
        comes_as(f, before + more, i),
{
    let at = came(f, i);
    if 0 <= at < before.len() {
        assert((before + more)[at] == before[at]);
    }
}

/// Rows that each give one or are left out: which each gives.
pub(in crate::kql) proof fn lemma_came(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    all: Seq<Record>,
)
    requires
        each_row(n, f) == Ok::<Seq<Record>, Stop>(all),
        forall|i: int| 0 <= i < n ==> ((#[trigger] f(i)) matches Ok(rows) ==> rows.len() == 1),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] comes_as(f, all, i),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        let before = each_row(m, f)->Ok_0;
        lemma_came(m, f, before);
        let last = match f(m as int) {
            Ok(last) => last,
            Err(_) => Seq::empty(),
        };
        assert(all =~= before + last);
        assert forall|i: int| 0 <= i < n implies #[trigger] comes_as(f, all, i) by {
            if i < m {
                lemma_comes_still(f, before, last, i);
            } else if f(i) is Ok {
                assert(came(f, i) == before.len());
                assert(last =~= seq![all[came(f, i)]]);
            }
        }
    }
}

/// What is made of each of those: made of the rows before, a row that was left out stays so.
pub(in crate::kql) proof fn lemma_through(
    gone: Seq<Text>,
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    all: Seq<Record>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        each_row(n, f) == Ok::<Seq<Record>, Stop>(all),
        forall|i: int| 0 <= i < n ==> ((#[trigger] f(i)) matches Ok(rows) ==> rows.len() == 1),
    ensures
        each_row(n, through(gone, f, g)) == super::hidden::dropped_all(
            gone,
            each_row(all.len(), g),
        ),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        let before = each_row(m, f)->Ok_0;
        lemma_through(gone, m, f, before, g);
        if f(m as int) is Ok {
            assert(all.len() == before.len() + 1);
            assert(through(gone, f, g)(m as int) == super::hidden::dropped_all(
                gone,
                g(before.len() as int),
            ));
            lemma_joined(gone, before.len(), g);
        } else {
            assert(all == before);
        }
    } else {
        assert(all_without(Seq::empty(), gone) =~= Seq::empty());
    }
}

/// One more row without some columns.
proof fn lemma_joined(gone: Seq<Text>, n: nat, g: spec_fn(int) -> Fate<Seq<Record>>)
    ensures
        super::hidden::dropped_all(gone, each_row(n + 1, g)) == match super::hidden::dropped_all(
            gone,
            each_row(n, g),
        ) {
            Err(stop) => Err(stop),
            Ok(done) => match super::hidden::dropped_all(gone, g(n as int)) {
                Err(Stop::Row) => Ok(done),
                Err(stop) => Err(stop),
                Ok(more) => Ok(done + more),
            },
        },
{
    if let (Ok(a), Ok(b)) = (each_row(n, g), g(n as int)) {
        assert(all_without(a + b, gone) =~= all_without(a, gone) + all_without(b, gone));
    }
}

/// How many rows came before one.
pub(in crate::kql) open spec fn came(f: spec_fn(int) -> Fate<Seq<Record>>, i: int) -> int {
    each_row(i as nat, f)->Ok_0.len() as int
}

/// What is made of each row where one may be left out first.
pub(in crate::kql) open spec fn through(
    gone: Seq<Text>,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
) -> spec_fn(int) -> Fate<Seq<Record>> {
    |i: int|
        match f(i) {
            Err(stop) => Err(stop),
            Ok(_) => super::hidden::dropped_all(gone, g(came(f, i))),
        }
}

// ------------------------------------------------------------------ all rows
/// What the stage over the columns allows, the stage does, once the columns are gone.
pub(in crate::kql) proof fn lemma_computed(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    y: Expand,
    f: Fate<Seq<Record>>,
)
    requires
        s.is == Does::Expand(x),
        placed(t, x, true) == x,
        covers_computed(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        reads_hidden(x, y),
        (held_table(q, listed_table(q, t, x), y).may)(f),
    ensures
        (expanded(q, t, s).may)(super::hidden::dropped_all(all_hidden(x), f)),
{
    let u = listed_table(q, t, x);
    let gone = all_hidden(x);
    let out = super::hidden::dropped_all(gone, f);
    assert(beside_it(q, t, x, y));
    lemma_beside_it(q, t, x, y);
    assert(expanded(q, t, s).may == then(t.may, expand_rows(q, t, s)));
    let g = choose|g: Fate<Seq<Record>>| #[trigger]
        (u.may)(g) && match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(more) => held_rows(q, u, y)(more)(f),
        };
    let all = |rows: Seq<Record>| row_by_row(rows.len(), listed_at(q, t, x, rows));
    assert(u.may == then(fitting(q, t), all));
    let h = choose|h: Fate<Seq<Record>>| #[trigger]
        fitting(q, t)(h) && match h {
            Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => all(rows)(g),
        };
    assert((t.may)(h));
    if let Ok(rows) = h {
        let one = listed_at(q, t, x, rows);
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(rows.len(), one, pick, g);
        let vs_of = |i: int|
            choose|vs: Seq<Fate<Value>>| #[trigger]
                lists_come(q, t, x, rows[i], vs) && pick(i) == with_lists(x, rows[i], vs);
        assert forall|i: int| 0 <= i < rows.len() implies lists_come(
            q,
            t,
            x,
            rows[i],
            #[trigger] vs_of(i),
        ) && pick(i) == with_lists(x, rows[i], vs_of(i)) by {
            assert(one(i, pick(i)));
        }
        match g {
            Err(stop) => {
                let less = |i: int|
                    choose|o: Fate<Seq<Record>>| #[trigger]
                        expands(q, t, s, rows[i], o) && match pick(i) {
                            Ok(_) => o is Ok,
                            Err(stop) => o == Err::<Seq<Record>, Stop>(stop),
                        };
                assert forall|i: int| 0 <= i < rows.len() implies expand_at(q, t, s, rows)(
                    i,
                    #[trigger] less(i),
                ) && match pick(i) {
                    Ok(_) => less(i) is Ok,
                    Err(stop) => less(i) == Err::<Seq<Record>, Stop>(stop),
                } by {
                    let vs = vs_of(i);
                    assert(values_covered(q, t, x, rows[i]));
                    let o = lemma_some_outcome(q, t, s, x, rows[i], vs);
                    assert(expands(q, t, s, rows[i], o));
                }
                lemma_same_stop(rows.len(), pick, less);
                assert(picks(rows.len(), expand_at(q, t, s, rows), less, out));
                assert(expand_rows(q, t, s)(rows)(out));
            },
            Ok(more) => {
                let held = held_at(q, u, y, more);
                let then_ = choose|p: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                    picks(more.len(), held, p, f);
                lemma_came(rows.len(), pick, more);
                lemma_through(gone, rows.len(), pick, more, then_);
                let less = through(gone, pick, then_);
                assert forall|i: int| 0 <= i < rows.len() implies expand_at(q, t, s, rows)(
                    i,
                    #[trigger] less(i),
                ) by {
                    let vs = vs_of(i);
                    assert(values_covered(q, t, x, rows[i]) && holds_none(x, rows[i]));
                    assert(fits_row(q, t, rows[i]));
                    assert(comes_as(pick, more, i));
                    if pick(i) is Err {
                        let o = lemma_some_outcome(q, t, s, x, rows[i], vs);
                        assert(o == less(i));
                    } else {
                        let at = came(pick, i);
                        assert(held(at, then_(at)));
                        assert(pick(i) == Ok::<Seq<Record>, Stop>(seq![more[at]]));
                        let values = outcomes::in_order(vs)->Ok_0;
                        assert(seq![more[at]][0] == seq![
                            over(rows[i], hidden_cells(x, values)),
                        ][0]);
                        lemma_one_computed(q, t, s, x, y, rows[i], vs, values, then_(at));
                    }
                }
                assert(picks(rows.len(), expand_at(q, t, s, rows), less, out));
                assert(expand_rows(q, t, s)(rows)(out));
            },
        }
    }
    assert(then(t.may, expand_rows(q, t, s))(out));
}

/// The columns are those of the stage, but for the lists'.
proof fn lemma_columns_but(q: Asked, t: Tabled, x: Expand, y: Expand, k: nat, c: Text)
    requires
        beside_it(q, t, x, y),
        k <= x.lists@.len(),
        !all_hidden(x).contains(c),
    ensures
        found(listed_columns(listed_table(q, t, x), y, k), c) == found(listed_columns(t, x, k), c),
    decreases k,
{
    let u = listed_table(q, t, x);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_columns_but(q, t, x, y, m, c);
        lemma_beside_it(q, t, x, y);
        let (a, b) = (listed_columns(u, y, m), listed_columns(t, x, m));
        let (name, to) = (name_of(x.lists@[m as int].0), x.lists@[m as int].1);
        assert(y.lists@[m as int].1 == to && name_of(y.lists@[m as int].0) == name);
        lemma_found_set(a, name, super::spread::asked_as(to), c);
        lemma_found_set(b, name, super::spread::asked_as(to), c);
    } else {
        lemma_hidden_found(t.columns, x, x.lists@.len(), c);
        if exists|i: int| 0 <= i < x.lists@.len() && #[trigger] hides_as(x, i) == c {
            let i = choose|i: int| 0 <= i < x.lists@.len() && #[trigger] hides_as(x, i) == c;
            assert(all_hidden(x)[i] == c);
        }
    }
}

/// The stage has none of the lists' columns.
proof fn lemma_none_made(q: Asked, t: Tabled, x: Expand, y: Expand, k: nat, i: int)
    requires
        beside_it(q, t, x, y),
        k <= x.lists@.len(),
        0 <= i < x.lists@.len(),
    ensures
        !has_column(listed_columns(t, x, k), hides_as(x, i)),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_none_made(q, t, x, y, m, i);
        lemma_beside_it(q, t, x, y);
        let before = listed_columns(t, x, m);
        let one = x.lists@[m as int];
        lemma_found_has(before, hides_as(x, i));
        lemma_found_has(listed_columns(t, x, k), hides_as(x, i));
        lemma_found_set(before, name_of(one.0), super::spread::asked_as(one.1), hides_as(x, i));
    }
}

/// Rows that have their texts have them without the lists' columns.
pub(in crate::kql) proof fn lemma_computed_fits(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    y: Expand,
    rows: Seq<Record>,
)
    requires
        s.is == Does::Expand(x),
        placed(t, x, true) == x,
        covers_computed(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        reads_hidden(x, y),
        all_fit(q, held_table(q, listed_table(q, t, x), y), rows),
    ensures
        expanded(q, t, s).columns == expanded_columns(t, x, x.lists@.len()),
        expanded(q, t, s).open == t.open,
        expanded(q, t, s).stored == t.stored,
        expanded(q, t, s).given == t.given,
        all_fit(q, expanded(q, t, s), all_without(rows, all_hidden(x))),
{
    let n = x.lists@.len();
    let (u, gone) = (listed_table(q, t, x), all_hidden(x));
    let (v, made) = (held_table(q, u, y), expanded(q, t, s));
    assert(beside_it(q, t, x, y));
    lemma_beside_it(q, t, x, y);
    let out = all_without(rows, gone);
    assert forall|i: int| 0 <= i < out.len() implies fits_row(q, made, #[trigger] out[i]) by {
        let row = rows[i];
        assert(fits_row(q, v, row));
        lemma_without(row, gone);
        let less = without(row, gone);
        assert(out[i] == less);
        assert forall|c: Text| #[trigger]
            found(made.columns, c) == Some(Type::Str) && q.names.contains(c) implies as_map(
            less,
        ).contains_key(kept_as(made.stored, c)) && !(one(
            as_map(less)[kept_as(made.stored, c)],
        ) is Missing) by {
            let (a, b) = (listed_columns(u, y, n), listed_columns(t, x, n));
            if let Some(index) = x.index {
                assert(y.index->0@ == index@);
                lemma_found_set(a, index@, Type::Long, c);
                lemma_found_set(b, index@, Type::Long, c);
            }
            let at = kept_as(made.stored, c);
            if gone.contains(c) {
                let k = choose|k: int| 0 <= k < gone.len() && #[trigger] gone[k] == c;
                assert(hides_as(x, k) == c);
                lemma_none_made(q, t, x, y, n, k);
                lemma_found_has(b, c);
            }
            lemma_columns_but(q, t, x, y, n, c);
            assert(found(v.columns, c) == Some(Type::Str));
            if gone.contains(at) {
                let k = choose|k: int| 0 <= k < gone.len() && #[trigger] gone[k] == at;
                assert(hides_as(x, k) == at);
                reveal_strlit("list::");
                assert(at[0] == 'l');
                assert(c == at);
            }
            assert(cell(less, at) == cell(row, at));
            lemma_keys(row, at);
            lemma_keys(less, at);
        }
    }
}

// ------------------------------------------------------------------ that it covers something
/// A `dynamic([…])` with a name is covered, over any table that has no `string` column of which
/// the query asks and no column of the lowering's own. No proof says so yet of what is asked
/// where there are several lists, a type or a limit: that a `split` of a text is never a stop,
/// and that the conversion of an element may always come to a value.
#[verifier::spinoff_prover]
proof fn check_a_list_is_covered(q: Asked, t: Tabled, x: Expand, e: Expr)
    requires
        !x.copied && !x.as_arrays && x.limit is None && x.index is None,
        x.lists@.len() == 1 && x.lists@[0].1 is None,
        x.lists@[0].0.gives matches Gives::Named(name, Some(value)) && value == e && doubled(name@)
            == name@,
        e.says matches Says::Dynamic(c) && super::frame::is_json(c),
        !has_column(t.columns, hides_as(x, 0)),
        forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str) || !q.names.contains(c),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() ==> holds_none(
                x,
                #[trigger] rows[i],
            ),
    ensures
        covers_computed(q, t, x),
{
    check_its_names(q, t, x, e);
    check_a_row_of_nothing(q, t, x, e);
    assert forall|row: Record| #[trigger] values_covered(q, t, x, row) by {
        check_a_written_values(q, t, x, e, row);
    }
    assert forall|y: Expand| #[trigger] reads_hidden(x, y) implies covers_expand(
        q,
        listed_table(q, t, x),
        y,
    ) by {
        check_its_column_is_covered(q, t, x, y);
    }
}

/// Its name is no other's.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn check_its_names(q: Asked, t: Tabled, x: Expand, e: Expr)
    requires
        !x.copied && !x.as_arrays && x.limit is None && x.index is None,
        x.lists@.len() == 1 && x.lists@[0].1 is None,
        x.lists@[0].0.gives matches Gives::Named(name, Some(value)) && value == e && doubled(name@)
            == name@,
        !may_keep(t.columns, e),
        !has_column(t.columns, hides_as(x, 0)),
    ensures
        are_computed(t.columns, x),
        lists_apart(t, x),
        casts_go(q, t, x),
{
    assert(is_computed(t.columns, x.lists@[0]));
    assert(name_of(x.lists@[0].0) != hides_as(x, 0)) by {
        reveal_strlit("list::");
        assert(hides_as(x, 0).len() == name_of(x.lists@[0].0).len() + 6);
    }
}

/// A row with no field is one of such a table.
#[verifier::spinoff_prover]
proof fn check_a_row_of_nothing(q: Asked, t: Tabled, x: Expand, e: Expr)
    requires
        x.lists@.len() == 1,
        x.lists@[0].0.gives matches Gives::Named(_, Some(value)) && value == e,
        e.says matches Says::Dynamic(c) && super::frame::is_json(c),
        forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str) || !q.names.contains(c),
    ensures
        exists|row: Record| #[trigger] fits_row(q, t, row) && values_covered(q, t, x, row),
{
    let none: Record = Seq::empty();
    check_a_written_values(q, t, x, e, none);
    assert(fits_row(q, t, none) && values_covered(q, t, x, none));
}

/// Its values are covered at any row.
#[verifier::spinoff_prover]
proof fn check_a_written_values(q: Asked, t: Tabled, x: Expand, e: Expr, row: Record)
    requires
        x.lists@.len() == 1,
        x.lists@[0].0.gives matches Gives::Named(_, Some(value)) && value == e,
        e.says matches Says::Dynamic(c) && super::frame::is_json(c),
    ensures
        values_covered(q, t, x, row),
{
    check_a_written_list(on_row(q, t, row), e);
}

/// Such a list means the same on any row.
#[verifier::spinoff_prover]
proof fn check_a_written_list(q: Asked, e: Expr)
    requires
        e.says matches Says::Dynamic(c) && super::frame::is_json(c),
    ensures
        covered(q, e),
        type_of(q, e) == Type::Dyn,
{
}

/// And so is the stage over its column.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn check_its_column_is_covered(q: Asked, t: Tabled, x: Expand, y: Expand)
    requires
        x.copied == false && x.as_arrays == false && x.limit is None && x.index is None,
        x.lists@.len() == 1 && x.lists@[0].1 is None,
        doubled(name_of(x.lists@[0].0)) == name_of(x.lists@[0].0),
        reads_hidden(x, y),
    ensures
        covers_expand(q, listed_table(q, t, x), y),
{
    let u = listed_table(q, t, x);
    let of = y.lists@[0];
    assert(list_of(of.0) == Some(hides_as(x, 0)));
    lemma_hidden_found(t.columns, x, 1, hides_as(x, 0));
    assert(super::spread::is_list(u.columns, of));
}

} // verus!
