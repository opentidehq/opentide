//! `mv-expand` and `mv-apply`: Microsoft's pages of each, the profile ("null
//! gives one row, an empty list none, a bag one for each key") and the
//! measured cases.
//!
//! The number that `with_itemindex` asks for goes under the name that the query writes, where
//! no column has it once every list is set. Measured on Kusto, it else goes under the first of
//! that name with 1, 2, … after it that no column has: of a table `(s, k)`,
//! `with_itemindex=k x=split(s, ",")` gives `s, k, x, k1`. The column that had the name
//! stays, and an `mv-apply`'s pipeline reads it under that name. Names are case-sensitive. Of a
//! table whose columns are not all known, a name that the query reads before is a column too,
//! unless a `project-away` or a `project-rename` takes it away since. The
//! lowering goes by that, and this meaning by the columns that are known: no theorem covers a
//! number of such a name (`kql::staged::hides_told`).
//!
//! No two lists have one column, as measured on Kusto. The first list of a name keeps it, and
//! a later one of `mv-expand` writes that column again where the table has it, so the last one
//! stays. Else it takes the first of the name with 1, 2, … after it that no column of the
//! table, no list and not the number has, and a list of no name the first such `Column`.
//! Each type goes with its own list.
//! Of a table whose columns are not all known, one that the query reads before is a column too:
//! the lowering goes by that, and this meaning, which has such a column only where its name
//! says its type, does not. No theorem covers two lists of one name.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{Does, Expand, Gives, Item, Stage};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::values::{by_row, converted, type_name};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, kept_as, loose, value};
#[cfg(verus_keep_ghost)]
use super::joined::numbered;
#[cfg(verus_keep_ghost)]
use super::named::{fresh, name_by};
#[cfg(verus_keep_ghost)]
use super::rows::{
    Rows, as_read, boxed, exactly, has_column, number_text, refused_table, row_by_row, set_column,
    set_value, then, with_rows,
};
#[cfg(verus_keep_ghost)]
use super::shapes::{set_columns, shape_step};
#[cfg(verus_keep_ghost)]
use super::{after, count_of, on_row, step};
#[cfg(verus_keep_ghost)]
use crate::told::applied::less;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, in_order, just};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, over};
use vstd::prelude::*;

verus! {

/// The lists of an `mv-expand` or an `mv-apply`.
pub(in crate::kql) open spec fn expand_of(s: Stage) -> Option<Expand> {
    match s.is {
        Does::Expand(x) => Some(x),
        Does::Apply(x, ..) => Some(x),
        _ => None,
    }
}

/// The name of a list's column: its own, or the column it is.
pub(in crate::kql) open spec fn list_name(t: Tabled, it: Item) -> Option<Text> {
    match it.gives {
        Gives::Named(name, Some(_)) => Some(name@),
        Gives::Unnamed(e) => match name_by(t.columns, e) {
            Some(name) => Some(name),
            None => Some(fresh(t.columns)),
        },
        _ => None,
    }
}

/// The name of the column of the elements' numbers, over the columns that the table has once
/// every list is set: the one that the query writes where none of them has it, else the first
/// of it with 1, 2, … after it that none has, as the names of a `join` go.
pub(in crate::kql) open spec fn index_name(columns: Seq<(Text, Type)>, index: Text) -> Text {
    if !has_column(columns, index) {
        index
    } else {
        numbered(columns, index, 1, columns.len() + 1)
    }
}

/// Whether an item is named by nothing: neither by the query nor by itself.
pub(in crate::kql) open spec fn is_unnamed(columns: Seq<(Text, Type)>, it: Item) -> bool {
    match it.gives {
        Gives::Unnamed(e) => name_by(columns, e) is None,
        Gives::Several(..) => true,
        _ => false,
    }
}

/// What a list is written as or named by itself.
pub(in crate::kql) open spec fn own_name(columns: Seq<(Text, Type)>, it: Item) -> Option<Text> {
    match it.gives {
        Gives::Named(name, _) => Some(name@),
        Gives::Unnamed(e) => name_by(columns, e),
        Gives::Several(..) => None,
    }
}

pub(in crate::kql) open spec fn own_names(columns: Seq<(Text, Type)>, x: Expand) -> Seq<
    Option<Text>,
> {
    x.lists@.map_values(|l: (Item, Option<Type>)| own_name(columns, l.0))
}

/// The names that no new one may be, as columns of any type: the table's, and after them
/// each of these.
pub(in crate::kql) open spec fn with_names(
    columns: Seq<(Text, Type)>,
    own: Seq<Option<Text>>,
) -> Seq<(Text, Type)>
    decreases own.len(),
{
    if own.len() == 0 {
        columns
    } else {
        let before = with_names(columns, own.drop_last());
        match own.last() {
            Some(name) => before.push((name, Type::Dyn)),
            None => before,
        }
    }
}

pub(in crate::kql) open spec fn taken_first(
    columns: Seq<(Text, Type)>,
    own: Seq<Option<Text>>,
    index: Option<Text>,
) -> Seq<(Text, Type)> {
    match index {
        Some(index) => with_names(columns, own).push((index, Type::Dyn)),
        None => with_names(columns, own),
    }
}

/// The names of the first `k` lists after the stage, and what no later name may be.
/// `rewrites` is of `mv-expand`.
pub(in crate::kql) open spec fn names_until(
    columns: Seq<(Text, Type)>,
    own: Seq<Option<Text>>,
    index: Option<Text>,
    rewrites: bool,
    k: nat,
) -> (Seq<Text>, Seq<(Text, Type)>)
    decreases k,
{
    if k == 0 {
        (Seq::empty(), taken_first(columns, own, index))
    } else {
        let (names, taken) = names_until(columns, own, index, rewrites, (k - 1) as nat);
        let one = own[k - 1];
        if one is Some && (!own.take(k - 1).contains(one) || rewrites && has_column(
            columns,
            one->0,
        )) {
            (names.push(one->0), taken)
        } else {
            let base = match one {
                Some(name) => name,
                None => "Column"@,
            };
            let new = numbered(taken, base, 1, taken.len() + 1);
            (names.push(new), taken.push((new, Type::Dyn)))
        }
    }
}

/// What each list is named, as texts.
pub(in crate::kql) open spec fn texts_of_own(own: Seq<Option<String>>) -> Seq<Option<Text>> {
    own.map_values(
        |name: Option<String>|
            match name {
                Some(name) => Some(name@),
                None => None,
            },
    )
}

/// A name for each of the first `k` lists.
pub(in crate::kql) proof fn lemma_names_until(
    columns: Seq<(Text, Type)>,
    own: Seq<Option<Text>>,
    index: Option<Text>,
    rewrites: bool,
    k: nat,
)
    ensures
        names_until(columns, own, index, rewrites, k).0.len() == k,
    decreases k,
{
    if k > 0 {
        lemma_names_until(columns, own, index, rewrites, (k - 1) as nat);
    }
}

/// Of two lists written as `a` and no column, the later is `a1`, measured; where the table has
/// `a`, `mv-expand` writes that column twice and `mv-apply` still makes `a1`.
proof fn check_two_lists_of_one_name(a: Text)
    ensures
        names_until(Seq::empty(), seq![Some(a), Some(a)], None, true, 2).0 == seq![
            a,
            a + number_text(1),
        ],
        names_until(seq![(a, Type::Str)], seq![Some(a), Some(a)], None, true, 2).0 == seq![a, a],
        names_until(seq![(a, Type::Str)], seq![Some(a), Some(a)], None, false, 2).0 == seq![
            a,
            a + number_text(1),
        ],
{
    reveal_with_fuel(names_until, 3);
    reveal_with_fuel(with_names, 3);
    reveal_with_fuel(numbered, 2);
    let own = seq![Some(a), Some(a)];
    assert(own.take(0) =~= Seq::<Option<Text>>::empty());
    assert(own.take(1) =~= seq![Some(a)]);
    assert(own.take(1)[0] == Some(a));
    assert(own.drop_last() =~= seq![Some(a)]);
    assert(own.drop_last().drop_last() =~= Seq::<Option<Text>>::empty());
    opentide_core::duration::lemma_decimal_text(1);
    assert(number_text(1).len() > 0) by {
        assert(opentide_core::duration::dec(Seq::<char>::empty()) == 0);
    }
    let second = a + number_text(1);
    assert(second != a) by {
        assert(second.len() > a.len());
    }
    assert(!has_column(seq![(a, Type::Dyn), (a, Type::Dyn)], second));
    assert(seq![(a, Type::Str)][0].0 == a);
    assert(!has_column(seq![(a, Type::Str), (a, Type::Dyn), (a, Type::Dyn)], second));
    assert(Seq::<(Text, Type)>::empty().push((a, Type::Dyn)).push((a, Type::Dyn)) =~= seq![
        (a, Type::Dyn),
        (a, Type::Dyn),
    ]);
    assert(seq![(a, Type::Str)].push((a, Type::Dyn)).push((a, Type::Dyn)) =~= seq![
        (a, Type::Str),
        (a, Type::Dyn),
        (a, Type::Dyn),
    ]);
}

/// Whether each list has a name of its own: none is unnamed, and no two have one name. Opaque:
/// most proofs take it as it is, and its quantifiers cost them much where it is open.
#[verifier::opaque]
pub(in crate::kql) open spec fn names_once(columns: Seq<(Text, Type)>, x: Expand) -> bool {
    &&& forall|k: int| 0 <= k < x.lists@.len() ==> !is_unnamed(columns, (#[trigger] x.lists@[k]).0)
    &&& forall|j: int, k: int|
        0 <= j < k < x.lists@.len() ==> own_name(columns, (#[trigger] x.lists@[j]).0) != own_name(
            columns,
            (#[trigger] x.lists@[k]).0,
        )
}

/// A list under this name.
pub(in crate::kql) open spec fn under_name(list: (Item, Option<Type>), name: Text) -> (
    Item,
    Option<Type>,
) {
    match list.0.gives {
        Gives::Named(_, Some(e)) | Gives::Unnamed(e) => (
            Item { gives: Gives::Named(text_named(name), Some(e)), ..list.0 },
            list.1,
        ),
        _ => list,
    }
}

/// The lists under the names that their columns get: the expand itself where each has a name
/// of its own.
pub(in crate::kql) open spec fn as_named(
    columns: Seq<(Text, Type)>,
    x: Expand,
    rewrites: bool,
) -> Expand {
    if names_once(columns, x) {
        x
    } else {
        let index = match x.index {
            Some(index) => Some(index@),
            None => None,
        };
        let names = names_until(columns, own_names(columns, x), index, rewrites, x.lists@.len()).0;
        let lists = Seq::new(x.lists@.len(), |k: int| under_name(x.lists@[k], names[k]));
        Expand { lists: choose|v: Vec<(Item, Option<Type>)>| v@ == lists, ..x }
    }
}

/// A `String` that says this.
pub(in crate::kql) open spec fn text_named(name: Text) -> String {
    choose|s: String| s@ == name
}

/// The expand with its lists ([`as_named`]) and its number ([`index_name`]) under the names
/// that their columns get: what the rows and the columns of a stage are said of.
pub(in crate::kql) open spec fn placed(t: Tabled, x: Expand, rewrites: bool) -> Expand {
    let named = as_named(t.columns, x, rewrites);
    match named.index {
        Some(index) => Expand {
            index: Some(
                text_named(index_name(listed_columns(t, named, named.lists@.len()), index@)),
            ),
            ..named
        },
        None => named,
    }
}

/// Whether each list has an expression and a name: Kusto refuses the others.
pub(in crate::kql) open spec fn well_listed(t: Tabled, x: Expand) -> bool {
    forall|k: int|
        0 <= k < x.lists@.len() ==> list_name(t, (#[trigger] x.lists@[k]).0) is Some
            && match x.lists@[k].0.gives {
            Gives::Named(_, Some(_)) | Gives::Unnamed(_) => true,
            _ => false,
        }
}

/// The elements a value expands to: "null gives one row, an empty list none,
/// a bag one for each key", each key a bag of one, or with `kind=array` the
/// list of the key and its value; any other value one row of itself.
pub(in crate::kql) open spec fn elements(v: Value, as_arrays: bool) -> Seq<Value> {
    match v {
        Value::Missing => seq![Value::Missing],
        Value::List(items) => items,
        Value::Map(entries) => entries.map_values(
            |e: (Text, Value)|
                if as_arrays {
                    Value::List(seq![Value::Str(e.0), e.1])
                } else {
                    Value::Map(seq![e])
                },
        ),
        _ => seq![v],
    }
}

/// What an element with no type asked comes to: what it is, or its own element where it is a
/// list of one, as of a column that holds one ([`super::super::read`]).
pub(in crate::kql) open spec fn as_it_is(el: Value) -> Comes {
    |f: Fate<Value>| f == Ok::<Value, Stop>(el) || f == Ok::<Value, Stop>(one(el))
}

/// What an element is as `to typeof(T)` asks, in a row that it stands in: with `dynamic` as it
/// is, as a text what `tostring` makes of it, and as any other type what the profile's row of
/// the type says, `typeof::long` and its like, which hold the measured answers: no conversion,
/// for a text is no number, whatever it says.
pub(in crate::kql) open spec fn typed_element(here: Asked, to: Type, el: Value) -> Comes {
    if loose(to) {
        as_it_is(el)
    } else if to == Type::Str {
        converted(here, just(el), Type::Dyn, to)
    } else {
        by_row(here, "conversion"@, "typeof::"@ + type_name(to), seq![just(el)])
    }
}

/// The same in some row of the table.
pub(in crate::kql) open spec fn typed_somewhere(q: Asked, t: Tabled, to: Type, el: Value) -> Comes {
    |f: Fate<Value>| exists|row: Record| #[trigger] typed_element(on_row(q, t, row), to, el)(f)
}

/// The most rows one row expands to: the longest list, cut at the limit.
pub(in crate::kql) open spec fn longest(lists: Seq<Seq<Value>>, limit: Option<int>) -> nat
    decreases lists.len(),
{
    if lists.len() == 0 {
        0
    } else {
        let before = longest(lists.drop_last(), None);
        let mine = lists.last().len();
        let most = if mine > before {
            mine
        } else {
            before
        };
        match limit {
            Some(n) => if n < 0 {
                0
            } else if n < most {
                n as nat
            } else {
                most
            },
            None => most,
        }
    }
}

/// Whether `vs` are outcomes of the lists of a row.
pub(in crate::kql) open spec fn list_values(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    vs: Seq<Fate<Value>>,
) -> bool
    decreases s, 0nat, 0nat,
{
    let lists = match s.is {
        Does::Expand(x) => x.lists@,
        Does::Apply(x, ..) => x.lists@,
        _ => Seq::empty(),
    };
    &&& vs.len() == lists.len()
    &&& forall|k: int|
        0 <= k < lists.len() ==> match lists[k].0.gives {
            Gives::Named(_, Some(e)) => value(on_row(q, t, row), e)(#[trigger] vs[k]),
            Gives::Unnamed(e) => value(on_row(q, t, row), e)(#[trigger] vs[k]),
            _ => false,
        }
}

/// Whether `g` is what a row expands to, of outcomes `vs` of its lists: a
/// row for each element, the lists side by side, a shorter one null past its
/// end, and each element's number in the index column.
pub(in crate::kql) open spec fn expansion(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    vs: Seq<Fate<Value>>,
    cs: Seq<Seq<Fate<Value>>>,
    g: Fate<Seq<Record>>,
) -> bool {
    let n = x.lists@.len();
    &&& vs.len() == n
    &&& cs.len() == n
    &&& if exists|k: int| 0 <= k < n && (#[trigger] vs[k]) is Err {
        exists|k: int|
            0 <= k < n && (#[trigger] vs[k]) is Err && g == Err::<Seq<Record>, Stop>(vs[k]->Err_0)
                && forall|j: int| 0 <= j < k ==> (#[trigger] vs[j]) is Ok
    } else {
        let lists = Seq::new(n, |k: int| elements(vs[k]->Ok_0, x.as_arrays));
        let many = longest(lists, count_of(after(q, t), x.limit));
        &&& forall|k: int|
            0 <= k < n ==> (#[trigger] cs[k]).len() == many && forall|j: int|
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
                }
        &&& g == each_row(many, rows_expanded(t, x, row, cs, n))
    }
}

/// The elements at one place of the first `n` lists.
pub(in crate::kql) open spec fn cells_at(cs: Seq<Seq<Fate<Value>>>, j: int, n: nat) -> Seq<
    Fate<Value>,
> {
    Seq::new(n, |k: int| cs[k][j])
}

/// The row at each place, or the first stop among its elements.
pub(in crate::kql) open spec fn rows_expanded(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    n: nat,
) -> spec_fn(int) -> Fate<Seq<Record>> {
    |j: int|
        match in_order(cells_at(cs, j, n)) {
            Err(stop) => Err(stop),
            Ok(_) => Ok(seq![expanded_row(t, x, row, cs, j, n)]),
        }
}

/// The row with this number that a row expands to: its first `k` lists set, and its number.
pub(in crate::kql) open spec fn expanded_row(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
) -> Record {
    let listed = listed_row(t, x, row, cs, j, k);
    match x.index {
        Some(index) => set_value(t.stored, listed, index@, Value::Int(j)),
        None => listed,
    }
}

/// The same without the number.
pub(in crate::kql) open spec fn listed_row(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
) -> Record
    decreases k,
{
    if 0 < k <= x.lists@.len() {
        let before = listed_row(t, x, row, cs, j, (k - 1) as nat);
        match list_name(t, x.lists@[k - 1].0) {
            Some(name) => set_value(t.stored, before, name, cs[k - 1][j]->Ok_0),
            None => before,
        }
    } else {
        row
    }
}

/// The columns after an expansion: each list's of its type, and after them the index, as
/// measured.
pub(in crate::kql) open spec fn expanded_columns(t: Tabled, x: Expand, k: nat) -> Seq<
    (Text, Type),
> {
    let listed = listed_columns(t, x, k);
    match x.index {
        Some(index) => set_column(listed, index@, Type::Long),
        None => listed,
    }
}

/// The same without the index.
pub(in crate::kql) open spec fn listed_columns(t: Tabled, x: Expand, k: nat) -> Seq<(Text, Type)>
    decreases k,
{
    if 0 < k <= x.lists@.len() {
        let before = listed_columns(t, x, (k - 1) as nat);
        match list_name(t, x.lists@[k - 1].0) {
            Some(name) => set_column(
                before,
                name,
                match x.lists@[k - 1].1 {
                    Some(to) => to,
                    None => Type::Dyn,
                },
            ),
            None => before,
        }
    } else {
        t.columns
    }
}

/// Whether `g` is what a row expands to, for some outcomes of its lists.
pub(in crate::kql) open spec fn expands(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    g: Fate<Seq<Record>>,
) -> bool
    decreases s, 1nat, 0nat,
{
    expand_of(s) is Some && exists|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        list_values(q, t, s, row, vs) && #[trigger] expansion(
            q,
            t,
            placed(t, expand_of(s)->0, s.is is Expand),
            row,
            vs,
            cs,
            g,
        )
}

/// Whether `g` is what the row with this number expands to.
pub(in crate::kql) open spec fn expand_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases s, 1nat, 1nat,
{
    |i: int, g: Fate<Seq<Record>>| expands(q, t, s, rows[i], g)
}

/// What `mv-expand` makes of rows, row by row.
pub(in crate::kql) open spec fn expand_rows(q: Asked, t: Tabled, s: Stage) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases s, 1nat, 2nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), expand_at(q, t, s, rows))
}

/// "`mv-expand`": each row once for each element of its lists, in their order.
pub(in crate::kql) open spec fn expanded(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    match expand_of(s) {
        Some(x) => if well_listed(before, x) {
            let documented = then(before.may, expand_rows(q, before, s));
            Tabled {
                columns: expanded_columns(
                    before,
                    placed(before, x, s.is is Expand),
                    x.lists@.len(),
                ),
                may: if x.as_arrays {
                    // As measured, a module may leave `kind=array` to a box
                    // of the stage.
                    |f: Fate<Seq<Record>>|
                        documented(f) || then(
                            before.may,
                            |rows: Seq<Record>| boxed(q, "mv-expand"@, seq![rows]),
                        )(f)
                } else {
                    documented
                },
                ..before
            }
        } else {
            refused_table(before)
        },
        None => before,
    }
}

/// The table after the first `n` stages of an `mv-apply`'s pipeline: as of any pipeline, the
/// rows that [`step`] allows with the columns that [`shape_step`] says. The columns say what
/// [`merged`] takes of a row, so a column that an `extend` adds has to be among them.
pub(in crate::kql) open spec fn applied_stages(q: Asked, start: Tabled, s: Stage, n: nat) -> Tabled
    decreases s, 1nat, n,
{
    match s.is {
        Does::Apply(_, stages, _) => if 0 < n <= stages@.len() {
            let before = applied_stages(q, start, s, (n - 1) as nat);
            let shape = shape_step(q, before, stages@[n - 1]);
            Tabled {
                columns: shape.columns,
                open: shape.open,
                stored: shape.stored,
                ..step(q, before, stages@[n - 1])
            }
        } else {
            start
        },
        _ => start,
    }
}

/// The number of stages of an `mv-apply`'s pipeline.
pub(in crate::kql) open spec fn stages_of(s: Stage) -> nat {
    match s.is {
        Does::Apply(_, stages, _) => stages@.len(),
        _ => 0,
    }
}

/// The table an `mv-apply`'s pipeline starts from: the rows one row expands
/// to.
pub(in crate::kql) open spec fn sub_table(before: Tabled, x: Expand, rows: Seq<Record>) -> Tabled {
    Tabled {
        columns: expanded_columns(before, placed(before, x, false), x.lists@.len()),
        may: exactly(Ok(rows)),
        ..before
    }
}

/// Whether a column is one of the lists of an `mv-apply`.
pub(in crate::kql) open spec fn is_listed(before: Tabled, x: Expand, name: Text) -> bool {
    exists|k: int|
        0 <= k < x.lists@.len() && list_name(before, (#[trigger] x.lists@[k]).0) == Some(name)
}

/// The columns after an `mv-apply`: the table's, without the lists that its
/// pipeline does not give, and with what the pipeline gives.
pub(in crate::kql) open spec fn applied_columns(before: Tabled, x: Expand, sub: Tabled) -> Seq<
    (Text, Type),
> {
    set_columns(
        before.columns.filter(
            |c: (Text, Type)| !is_listed(before, x, c.0) || has_column(sub.columns, c.0),
        ),
        sub.columns,
        sub.columns.len(),
    )
}

/// The first `n` columns of a pipeline's row put into another, as each table
/// stores them.
pub(in crate::kql) open spec fn put_columns(
    before: Tabled,
    sub: Tabled,
    into: Record,
    made: Record,
    n: nat,
) -> Record
    decreases n,
{
    if 0 < n <= sub.columns.len() {
        let name = sub.columns[n - 1].0;
        set_value(
            before.stored,
            put_columns(before, sub, into, made, (n - 1) as nat),
            name,
            column(Value::Map(made), kept_as(sub.stored, name)),
        )
    } else {
        into
    }
}

/// Whether a row's column is where one of an `mv-apply`'s lists is kept.
pub(in crate::kql) open spec fn list_key(before: Tabled, x: Expand) -> spec_fn(Text) -> bool {
    |key: Text|
        exists|k: int|
            0 <= k < x.lists@.len() && (list_name(before, (#[trigger] x.lists@[k]).0) matches Some(
                name,
            ) && kept_as(before.stored, name) == key)
}

/// A row of an `mv-apply`: the row it was applied to, without its lists, with
/// what its pipeline gave; a null that the pipeline gives is one, also where
/// the row has a column of the name, as measured (`project i=int(null)`).
pub(in crate::kql) open spec fn merged(
    before: Tabled,
    x: Expand,
    sub: Tabled,
    row: Record,
    made: Record,
) -> Record {
    let kept = less(row, list_key(before, x));
    put_columns(
        before,
        sub,
        // Of a pipeline whose columns are not all known, the others as they are.
        if sub.open {
            over(kept, made)
        } else {
            kept
        },
        made,
        sub.columns.len(),
    )
}

/// The rows that an `mv-apply` gives of those that its pipeline made of one row.
pub(in crate::kql) open spec fn given_back(
    before: Tabled,
    x: Expand,
    made_of: Tabled,
    row: Record,
    made: Seq<Record>,
) -> Seq<Record> {
    made.map_values(|m: Record| merged(before, x, made_of, row, m))
}

/// Whether `g` is what an `mv-apply` makes of one row: of the rows it
/// expands to, `h` an outcome of its pipeline.
pub(in crate::kql) open spec fn applies(
    q: Asked,
    before: Tabled,
    s: Stage,
    row: Record,
    sub: Fate<Seq<Record>>,
    h: Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
) -> bool
    decreases s, 2nat, 1nat,
{
    match expand_of(s) {
        Some(x) => {
            &&& expands(q, before, s, row, sub)
            &&& match sub {
                Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => {
                    let made_of = applied_stages(q, sub_table(before, x, rows), s, stages_of(s));
                    &&& (made_of.may)(h)
                    &&& g == match h {
                        Err(stop) => Err::<Seq<Record>, Stop>(stop),
                        Ok(made) => Ok::<Seq<Record>, Stop>(
                            given_back(
                                before,
                                as_named(before.columns, x, false),
                                made_of,
                                row,
                                made,
                            ),
                        ),
                    }
                },
            }
        },
        None => false,
    }
}

/// Whether `g` is what `mv-apply` makes of the row with this number.
pub(in crate::kql) open spec fn apply_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases s, 2nat, 2nat,
{
    |i: int, g: Fate<Seq<Record>>|
        exists|sub: Fate<Seq<Record>>, h: Fate<Seq<Record>>| #[trigger]
            outcomes(sub, h) && applies(q, t, s, rows[i], sub, h, g)
}

/// Any two outcomes: what [`apply_at`] is asked by. A call of the recursion that it is part of
/// is no such mark, for a proof outside the recursion can't name that call.
pub(in crate::kql) open spec fn outcomes(sub: Fate<Seq<Record>>, h: Fate<Seq<Record>>) -> bool {
    true
}

/// What `mv-apply` makes of rows, row by row.
pub(in crate::kql) open spec fn apply_rows(q: Asked, t: Tabled, s: Stage) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases s, 2nat, 3nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), apply_at(q, t, s, rows))
}

/// "`mv-apply`": for each row, its pipeline over the rows its lists expand
/// to, each with the row's other columns.
pub(in crate::kql) open spec fn applied(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 3nat, 0nat,
{
    match expand_of(s) {
        Some(x) => if well_listed(before, x) {
            let shape = applied_stages(q, sub_table(before, x, Seq::empty()), s, stages_of(s));
            Tabled {
                columns: applied_columns(before, as_named(before.columns, x, false), shape),
                open: before.open || shape.open,
                // A column that a row lacks and one it has as missing are one to KQL, so the
                // rows are as it reads them.
                may: as_read(before.stored, then(before.may, apply_rows(q, before, s))),
                ..before
            }
        } else {
            refused_table(before)
        },
        None => before,
    }
}

} // verus!
