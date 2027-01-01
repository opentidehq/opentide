//! `mv-expand` (#5243): the lowering of the stage makes a row for each element of the lists,
//! as KQL's meaning says.
//!
//! Covered are `dynamic` columns of the table by their names, each under its own name or a new
//! one, with a column for the number of each element or none. None of them may be a copy of
//! another column ([`super::copies::mark_copied`]): the lowering then reads the list of that
//! one. Of several lists in one row, either none is null or not every other is empty
//! ([`disagree`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::longest;
use opentide_semantics::value::{Record, Text, Value, column, one, over, with};
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

use super::Kql;
use super::extended::lemma_set_fits;
use super::frame::known;
use super::meaning::tables::expanded::{
    as_it_is, at_of, elements, expand_at, expand_of, expand_rows, expanded, expanded_columns,
    expanded_row, expands, expansion, first_stop_of, list_name, list_values, listed_columns,
    listed_row, longest as longest_meant, well_listed,
};
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{has_column, picks, row_by_row, set_column, then};
use super::meaning::tables::shapes::shape_step;
use super::meaning::values::{held_as, reading};
use super::meaning::{self, Asked, Tabled, found, kept_as};
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, runs, sees, stands, walks_stage,
};
use super::tree::{Does, Expand, Expr, Gives, Item, Says, Stage, Stands};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::Value as _;
use crate::made::nodes::{each_two, is_node, lemma_expand_says, lemma_two_names};
use crate::made::{Reads as _, says_plan};
use crate::told::expanded::{
    self as node, Opening, cell, count, element_at, lists_of, row_at, rows_of, set_at, spread,
};
use crate::told::plans::lemma_node;

verus! {

// ------------------------------------------------------------------ what is covered
/// The column of the table that an item is, by its name.
pub(in crate::kql) open spec fn list_of(it: Item) -> Option<Text> {
    match it.gives {
        Gives::Named(_, Some(e)) => column_of(e),
        Gives::Unnamed(e) => column_of(e),
        _ => None,
    }
}

/// The column that an expression is, by its name.
pub(in crate::kql) open spec fn column_of(e: Expr) -> Option<Text> {
    match e.says {
        Says::Name(n) => if n.stands is Nothing {
            Some(n.text@)
        } else {
            None
        },
        _ => None,
    }
}

/// The name of the column of its elements.
pub(in crate::kql) open spec fn name_of(it: Item) -> Text {
    match it.gives {
        Gives::Named(name, _) => name@,
        _ => list_of(it)->0,
    }
}

/// Whether a list is a `dynamic` column by its name, and its elements stay as they are.
pub(in crate::kql) open spec fn is_list(
    columns: Seq<(Text, Type)>,
    of: (Item, Option<Type>),
) -> bool {
    &&& list_of(of.0) matches Some(c) && found(columns, c) == Some(Type::Dyn)
    &&& of.1 matches Some(to) ==> to == Type::Dyn
}

/// Whether the first `n` lists are such ones, no two of one name.
pub(in crate::kql) open spec fn some_lists(columns: Seq<(Text, Type)>, x: Expand, n: nat) -> bool {
    &&& forall|k: int| 0 <= k < n ==> is_list(columns, #[trigger] x.lists@[k])
    &&& forall|j: int, k: int|
        0 <= j < k < n ==> name_of((#[trigger] x.lists@[j]).0) != name_of(
            (#[trigger] x.lists@[k]).0,
        )
}

/// Whether the lowering reads each list as the column that it is.
pub(in crate::kql) open spec fn are_lists(columns: Seq<(Text, Type)>, x: Expand) -> bool {
    &&& !x.copied
    &&& !x.as_arrays
    &&& x.limit is None
    &&& x.lists@.len() > 0
    &&& some_lists(columns, x, x.lists@.len())
}

/// The value that the `k`th list holds in a row.
pub(in crate::kql) open spec fn held(x: Expand, row: Record, k: int) -> Value {
    column(Value::Map(row), doubled(list_of(x.lists@[k].0)->0))
}

/// Whether a list of a row is null and one that is not has nothing in it, and none has more.
/// KQL makes one row of these, as it does where all are null. The lowering makes none
/// (#5624).
pub(in crate::kql) open spec fn disagree(x: Expand, row: Record) -> bool {
    let n = x.lists@.len();
    &&& exists|k: int| 0 <= k < n && #[trigger] held(x, row, k) is Missing
    &&& exists|k: int| 0 <= k < n && !(#[trigger] held(x, row, k) is Missing)
    &&& forall|k: int|
        0 <= k < n ==> #[trigger] held(x, row, k) is Missing || elements(
            held(x, row, k),
            false,
        ).len() == 0
}

/// Whether the names that the stage gives are ones that a module has as they are, and the
/// number has one of its own.
pub(in crate::kql) open spec fn names_well(t: Tabled, x: Expand) -> bool {
    &&& forall|k: int|
        0 <= k < x.lists@.len() ==> doubled(name_of((#[trigger] x.lists@[k]).0)) == name_of(
            x.lists@[k].0,
        )
    &&& x.index matches Some(index) ==> doubled(index@) == index@ && !has_column(t.columns, index@)
        && forall|k: int| 0 <= k < x.lists@.len() ==> name_of((#[trigger] x.lists@[k]).0) != index@
}

/// Whether the proof covers an `mv-expand` of a table.
pub(in crate::kql) open spec fn covers_expand(q: Asked, t: Tabled, x: Expand) -> bool {
    &&& are_lists(t.columns, x)
    &&& names_well(t, x)
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> !disagree(x, #[trigger] rows[i])
}

// ------------------------------------------------------------------ what the lowering makes
/// Whether a pair has the column that a list is, as a module has its name, and the name of
/// its elements.
pub(in crate::kql) open spec fn makes(pair: (String, String), it: Item) -> bool {
    &&& list_of(it) matches Some(c) && pair.0@ == doubled(c)
    &&& pair.1@ == name_of(it)
}

/// Whether these are the pairs of all lists.
pub(in crate::kql) open spec fn are_pairs(pairs: Seq<(String, String)>, x: Expand) -> bool {
    &&& pairs.len() == x.lists@.len()
    &&& forall|k: int| 0 <= k < pairs.len() ==> makes(#[trigger] pairs[k], x.lists@[k].0)
}

/// The columns with the first `k` lists under their names.
pub(in crate::kql) open spec fn spread_columns(
    columns: Seq<(Text, Type)>,
    x: Expand,
    k: nat,
) -> Seq<(Text, Type)>
    decreases k,
{
    if k == 0 {
        columns
    } else {
        set_column(
            spread_columns(columns, x, (k - 1) as nat),
            name_of(x.lists@[k - 1].0),
            Type::Dyn,
        )
    }
}

/// What the node of the stage has beside its name.
pub(in crate::kql) open spec fn members(
    from: formal::Json,
    pairs: Seq<(String, String)>,
    index: Option<Text>,
) -> Seq<(Text, formal::Json)> {
    let (first, last) = (
        seq![("input"@, from), ("columns"@, each_two(pairs))],
        seq![
            ("missing"@, DropKeep::Keep.formal()),
            ("empty"@, DropKeep::Drop.formal()),
            ("maps"@, Maps::Entries.formal()),
        ],
    );
    match index {
        Some(name) => first + seq![("index"@, formal::Json::Str(name))] + last,
        None => first + last,
    }
}

/// The name of the number of each element.
pub(in crate::kql) open spec fn index_of(x: Expand) -> Option<Text> {
    match x.index {
        Some(index) => Some(index@),
        None => None,
    }
}

/// Whether a table has a row for each element of the lists of another.
pub(in crate::kql) open spec fn is_spread(from: Table, to: Table, x: Expand) -> bool {
    &&& known(to.columns@) == match x.index {
        Some(index) => set_column(
            spread_columns(known(from.columns@), x, x.lists@.len()),
            index@,
            Type::Long,
        ),
        None => spread_columns(known(from.columns@), x, x.lists@.len()),
    }
    &&& to.open == from.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& to.split == from.split
    &&& exists|pairs: Seq<(String, String)>| #[trigger]
        are_pairs(pairs, x) && is_node(
            to.plan.formal(),
            "expand"@,
            members(from.plan.formal(), pairs, index_of(x)),
        )
}

// ------------------------------------------------------------------ the node
/// What the node is told.
pub(in crate::kql) open spec fn opening(x: Expand) -> Opening {
    Opening {
        columns: Seq::new(
            x.lists@.len(),
            |k: int| (doubled(list_of(x.lists@[k].0)->0), name_of(x.lists@[k].0)),
        ),
        index: index_of(x),
        missing: DropKeep::Keep,
        empty: DropKeep::Drop,
        maps: Maps::Entries,
    }
}

/// What the node is read as.
proof fn lemma_read(
    j: formal::Json,
    from: formal::Json,
    pairs: Seq<(String, String)>,
    x: Expand,
    p: means_as::Plan,
)
    requires
        says_plan(j, p),
        are_pairs(pairs, x),
        is_node(j, "expand"@, members(from, pairs, index_of(x))),
    ensures
        p matches means_as::Plan::Expand { input, columns, index, missing, empty, maps }
            && says_plan(from, *input) && columns == opening(x).columns && index == index_of(x)
            && missing == means_as::Choice::Set(DropKeep::Keep) && empty == means_as::Choice::Set(
            DropKeep::Drop,
        ) && maps == means_as::Choice::Set(Maps::Entries),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("columns");
    reveal_strlit("index");
    reveal_strlit("missing");
    reveal_strlit("empty");
    reveal_strlit("maps");
    let all = members(from, pairs, index_of(x));
    assert("node"@[0] == 'n' && "input"@[1] == 'n' && "index"@[2] == 'd' && "input"@[2] == 'p'
        && "columns"@[0] == 'c' && "missing"@[0] == 'm' && "missing"@.len() == 7 && "maps"@.len()
        == 4 && "empty"@[0] == 'e');
    lemma_node(j, "expand"@, all);
    assert(all[0].0 == "input"@ && all[1].0 == "columns"@);
    let n = if x.index is Some {
        3int
    } else {
        2int
    };
    assert(all[n].0 == "missing"@ && all[n + 1].0 == "empty"@ && all[n + 2].0 == "maps"@);
    if x.index is Some {
        assert(all[2].0 == "index"@);
    } else {
        assert(get(j, "index"@) is None);
    }
    lemma_expand_says(j, p);
    DropKeep::Keep.lemma_reads();
    DropKeep::Drop.lemma_reads();
    Maps::Entries.lemma_reads();
    lemma_two_names(pairs);
    if let means_as::Plan::Expand { columns, .. } = p {
        assert(columns =~= opening(x).columns) by {
            assert forall|k: int| 0 <= k < pairs.len() implies (pairs[k].0@, pairs[k].1@)
                == #[trigger] opening(x).columns[k] by {
                assert(makes(pairs[k], x.lists@[k].0));
            }
        }
    }
}

// ------------------------------------------------------------------ one row
/// The longest of some lists, as the meaning counts them.
proof fn lemma_longest_meant(lists: Seq<Seq<Value>>)
    ensures
        forall|c: int|
            0 <= c < lists.len() ==> (#[trigger] lists[c]).len() <= longest_meant(lists, None),
        longest_meant(lists, None) == 0 || exists|c: int|
            0 <= c < lists.len() && (#[trigger] lists[c]).len() == longest_meant(lists, None),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_last();
        lemma_longest_meant(rest);
        assert(lists[lists.len() - 1] == lists.last());
        assert forall|c: int| 0 <= c < lists.len() implies (#[trigger] lists[c]).len()
            <= longest_meant(lists, None) by {
            if c < rest.len() {
                assert(rest[c] == lists[c]);
            }
        }
        if longest_meant(rest, None) >= lists.last().len() && longest_meant(rest, None) > 0 {
            let c = choose|c: int|
                0 <= c < rest.len() && (#[trigger] rest[c]).len() == longest_meant(rest, None);
            assert(lists[c] == rest[c]);
        }
    }
}

/// The lists of a row as the meaning has them.
spec fn meant_lists(x: Expand, row: Record) -> Seq<Seq<Value>> {
    Seq::new(x.lists@.len(), |k: int| elements(held(x, row, k), x.as_arrays))
}

/// The elements of a list are the same, but that a column which is not there has one that is
/// null.
proof fn lemma_one_list(x: Expand, t: Tuple, k: int)
    requires
        0 <= k < x.lists@.len(),
        !x.as_arrays,
    ensures
        ({
            let (a, b) = (meant_lists(x, t.row)[k], lists_of(t, opening(x))[k]);
            &&& cell(t, opening(x).columns[k].0) == held(x, t.row, k)
            &&& held(x, t.row, k) is Missing ==> a == seq![Value::Missing] && b.len() == 0
            &&& !(held(x, t.row, k) is Missing) ==> a == b
        }),
{
    let o = opening(x);
    assert(o.columns[k].0 == doubled(list_of(x.lists@[k].0)->0));
    assert(lists_of(t, o)[k] == node::elements(cell(t, o.columns[k].0), o.maps));
    if let Value::Map(entries) = held(x, t.row, k) {
        assert(elements(held(x, t.row, k), false) =~= node::elements(
            held(x, t.row, k),
            Maps::Entries,
        ));
    }
}

/// A row gives as many as the meaning says.
proof fn lemma_as_many(x: Expand, t: Tuple)
    requires
        x.lists@.len() > 0,
        !x.as_arrays,
        !disagree(x, t.row),
    ensures
        longest_meant(meant_lists(x, t.row), None) == count(t, opening(x)),
{
    let o = opening(x);
    let (a, b) = (meant_lists(x, t.row), lists_of(t, o));
    lemma_longest_meant(a);
    node::lemma_longest(b);
    assert(a.len() == b.len() == x.lists@.len());
    assert forall|k: int| 0 <= k < x.lists@.len() implies #[trigger] a[k].len() == b[k].len() || (
    held(x, t.row, k) is Missing && a[k].len() == 1 && b[k].len() == 0) by {
        lemma_one_list(x, t, k);
    }
    let (m, n) = (longest_meant(a, None), longest(b));
    if n > 0 {
        let c = choose|c: int| 0 <= c < b.len() && (#[trigger] b[c]).len() == n;
        assert(a[c].len() == n);
        if m > n {
            let d = choose|d: int| 0 <= d < a.len() && (#[trigger] a[d]).len() == m;
            assert(b[d].len() <= n);
        }
    } else if node::all_missing(t, o) {
        lemma_one_list(x, t, 0);
        assert(cell(t, o.columns[0].0) is Missing);
        assert(a[0].len() == 1);
        if m > 1 {
            let d = choose|d: int| 0 <= d < a.len() && (#[trigger] a[d]).len() == m;
            assert(b[d].len() == 0);
        }
    } else {
        let c = choose|c: int|
            0 <= c < o.columns.len() && !((#[trigger] cell(t, o.columns[c].0)) is Missing);
        lemma_one_list(x, t, c);
        assert(!(held(x, t.row, c) is Missing));
        assert forall|k: int| 0 <= k < x.lists@.len() implies #[trigger] held(
            x,
            t.row,
            k,
        ) is Missing || elements(held(x, t.row, k), false).len() == 0 by {
            lemma_one_list(x, t, k);
            assert(b[k].len() == 0);
            assert(a[k] == elements(held(x, t.row, k), false));
        }
        assert forall|k: int| 0 <= k < x.lists@.len() implies !(#[trigger] held(
            x,
            t.row,
            k,
        ) is Missing) by {}
        if m > 0 {
            let d = choose|d: int| 0 <= d < a.len() && (#[trigger] a[d]).len() == m;
            assert(!(held(x, t.row, d) is Missing));
            assert(b[d].len() == 0);
        }
    }
}

/// What the lists of a row come to.
spec fn values_held(x: Expand, row: Record) -> Seq<Fate<Value>> {
    Seq::new(x.lists@.len(), |k: int| Ok::<Value, Stop>(held(x, row, k)))
}

/// What their elements do.
spec fn cells_held(x: Expand, t: Tuple) -> Seq<Seq<Fate<Value>>> {
    Seq::new(x.lists@.len(), |k: int| column_held(x, t, k))
}

spec fn column_held(x: Expand, t: Tuple, k: int) -> Seq<Fate<Value>> {
    Seq::new(
        count(t, opening(x)),
        |j: int| Ok::<Value, Stop>(element_at(lists_of(t, opening(x))[k], j)),
    )
}

/// A column of the row comes to what it holds.
proof fn lemma_held_comes(q: Asked, t: Tabled, row: Record, e: Expr)
    requires
        t.stored == Map::<Text, Text>::empty(),
        column_of(e) matches Some(c) && found(t.columns, c) == Some(Type::Dyn),
    ensures
        meaning::value(on_row(q, t, row), e)(Ok(column(Value::Map(row), doubled(column_of(e)->0)))),
{
    let here = on_row(q, t, row);
    let c = column_of(e)->0;
    let v = column(Value::Map(row), doubled(c));
    assert(kept_as(here.stored, c) == doubled(c));
    assert(meaning::value(here, e) == meaning::plain(here, e));
    assert(meaning::plain(here, e) == meaning::read(here, c, Type::Dyn));
    assert(reading(v, false, v));
    assert(crate::told::outcomes::just(v)(Ok::<Value, Stop>(v)));
    assert(held_as(v, Type::Dyn)(Ok::<Value, Stop>(v)));
}

/// None of these stops.
proof fn lemma_no_stop(cs: Seq<Seq<Fate<Value>>>, n: nat)
    requires
        n <= cs.len(),
        forall|k: int, j: int|
            0 <= k < cs.len() && 0 <= j < cs[k].len() ==> (#[trigger] cs[k][j]) is Ok,
    ensures
        first_stop_of(cs, n) is None,
    decreases n,
{
    if n > 0 {
        lemma_no_stop(cs, (n - 1) as nat);
        assert forall|j: int| 0 <= j < cs[n - 1].len() implies !((#[trigger] at_of(
            cs,
            n,
            j,
        )) is Err) by {
            assert(cs[n - 1][j] is Ok);
        }
    }
}

/// The columns are those of the meaning.
proof fn lemma_columns(t: Tabled, x: Expand, k: nat)
    requires
        k <= x.lists@.len(),
        are_lists(t.columns, x),
    ensures
        listed_columns(t, x, k) == spread_columns(t.columns, x, k),
    decreases k,
{
    if k > 0 {
        lemma_columns(t, x, (k - 1) as nat);
        assert(is_list(t.columns, x.lists@[k - 1]));
        assert(list_name(t, x.lists@[k - 1].0) == Some(name_of(x.lists@[k - 1].0)));
    }
}

/// The row with its first `k` lists set is the node's, and has its texts.
proof fn lemma_listed(q: Asked, t: Tabled, x: Expand, tuple: Tuple, j: int, k: nat)
    requires
        k <= x.lists@.len(),
        0 <= j < count(tuple, opening(x)),
        are_lists(t.columns, x),
        names_well(t, x),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, tuple.row),
    ensures
        ({
            let row = listed_row(t, x, tuple.row, cells_held(x, tuple), j, k);
            &&& row == over(tuple.row, set_at(tuple, opening(x), j).take(k as int))
            &&& fits_row(q, Tabled { columns: listed_columns(t, x, k), ..t }, row)
        }),
    decreases k,
{
    let all = set_at(tuple, opening(x), j);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_listed(q, t, x, tuple, j, m);
        let it = x.lists@[m as int];
        let name = name_of(it.0);
        assert(is_list(t.columns, it));
        assert(list_name(t, it.0) == Some(name));
        let v = element_at(lists_of(tuple, opening(x))[m as int], j);
        assert(cells_held(x, tuple)[m as int] == column_held(x, tuple, m as int));
        assert(cells_held(x, tuple)[m as int][j] == Ok::<Value, Stop>(v));
        assert(all[m as int] == (name, v));
        assert(all.take(k as int).drop_last() =~= all.take(m as int));
        assert(all.take(k as int).last() == all[m as int]);
        lemma_set_fits(
            q,
            Tabled { columns: listed_columns(t, x, m), ..t },
            Tabled { columns: listed_columns(t, x, k), ..t },
            listed_row(t, x, tuple.row, cells_held(x, tuple), j, m),
            name,
            Type::Dyn,
            v,
        );
    } else {
        assert(all.take(0) =~= Seq::empty());
    }
}

/// The row with its number too.
proof fn lemma_row(q: Asked, t: Tabled, x: Expand, tuple: Tuple, j: int)
    requires
        0 <= j < count(tuple, opening(x)),
        are_lists(t.columns, x),
        names_well(t, x),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, tuple.row),
    ensures
        ({
            let n = x.lists@.len();
            let row = expanded_row(t, x, tuple.row, cells_held(x, tuple), j, n);
            &&& row == row_at(tuple, opening(x), j).row
            &&& fits_row(q, Tabled { columns: expanded_columns(t, x, n), ..t }, row)
        }),
{
    let n = x.lists@.len();
    let all = set_at(tuple, opening(x), j);
    lemma_listed(q, t, x, tuple, j, n);
    assert(all.take(n as int) =~= all);
    if let Some(index) = x.index {
        lemma_set_fits(
            q,
            Tabled { columns: listed_columns(t, x, n), ..t },
            Tabled { columns: expanded_columns(t, x, n), ..t },
            listed_row(t, x, tuple.row, cells_held(x, tuple), j, n),
            index@,
            Type::Long,
            Value::Int(j),
        );
    }
}

/// The elements of each list are ones that the meaning allows.
proof fn lemma_cells(x: Expand, t: Tuple, k: int, j: int)
    requires
        0 <= k < x.lists@.len(),
        0 <= j < count(t, opening(x)),
        !x.as_arrays,
    ensures
        ({
            let list = meant_lists(x, t.row)[k];
            let el = if j < list.len() {
                list[j]
            } else {
                Value::Missing
            };
            as_it_is(el)(#[trigger] column_held(x, t, k)[j])
        }),
{
    lemma_one_list(x, t, k);
}

/// Such outcomes are what a row expands to.
proof fn lemma_expands(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    vs: Seq<Fate<Value>>,
    cs: Seq<Seq<Fate<Value>>>,
    g: Fate<Seq<Record>>,
)
    requires
        expand_of(s) is Some,
        list_values(q, t, s, row, vs),
        expansion(q, t, expand_of(s)->0, row, vs, cs, g),
    ensures
        expands(q, t, s, row, g),
{
    reveal_with_fuel(list_values, 2);
}

/// What a row gives is what the meaning allows of it.
proof fn lemma_one_row(q: Asked, t: Tabled, s: Stage, x: Expand, tuple: Tuple)
    requires
        s.is matches Does::Expand(of) && of == x,
        are_lists(t.columns, x),
        names_well(t, x),
        !disagree(x, tuple.row),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, tuple.row),
    ensures
        expands(q, t, s, tuple.row, Ok::<Seq<Record>, Stop>(bare_rows(rows_of(tuple, opening(x))))),
        all_fit(
            q,
            Tabled { columns: expanded_columns(t, x, x.lists@.len()), ..t },
            bare_rows(rows_of(tuple, opening(x))),
        ),
{
    let n = x.lists@.len();
    let o = opening(x);
    let (vs, cs) = (values_held(x, tuple.row), cells_held(x, tuple));
    let g = Ok::<Seq<Record>, Stop>(bare_rows(rows_of(tuple, o)));
    assert forall|k: int| 0 <= k < n implies match x.lists@[k].0.gives {
        Gives::Named(_, Some(e)) => meaning::value(on_row(q, t, tuple.row), e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => meaning::value(on_row(q, t, tuple.row), e)(#[trigger] vs[k]),
        _ => false,
    } by {
        assert(is_list(t.columns, x.lists@[k]));
        match x.lists@[k].0.gives {
            Gives::Named(_, Some(e)) => lemma_held_comes(q, t, tuple.row, e),
            Gives::Unnamed(e) => lemma_held_comes(q, t, tuple.row, e),
            _ => {},
        }
    }
    assert(list_values(q, t, s, tuple.row, vs));
    let lists = Seq::new(n, |k: int| elements(vs[k]->Ok_0, x.as_arrays));
    assert(lists =~= meant_lists(x, tuple.row));
    lemma_as_many(x, tuple);
    let many = count(tuple, o);
    assert forall|k: int| 0 <= k < n implies (#[trigger] cs[k]).len() == many && forall|j: int|
        0 <= j < many ==> {
            let el = if j < lists[k].len() {
                lists[k][j]
            } else {
                Value::Missing
            };
            as_it_is(el)(#[trigger] cs[k][j])
        } by {
        assert(cs[k] == column_held(x, tuple, k));
        assert forall|j: int| 0 <= j < many implies as_it_is(
            if j < lists[k].len() {
                lists[k][j]
            } else {
                Value::Missing
            },
        )(#[trigger] cs[k][j]) by {
            lemma_cells(x, tuple, k, j);
        }
    }
    assert forall|k: int| 0 <= k < n implies is_list(t.columns, #[trigger] x.lists@[k]) by {}
    lemma_no_stop(cs, n);
    let out = Seq::new(many, |j: int| expanded_row(t, x, tuple.row, cs, j, n));
    assert forall|j: int| 0 <= j < many implies #[trigger] bare_rows(rows_of(tuple, o))[j] == out[j]
        && fits_row(q, Tabled { columns: expanded_columns(t, x, n), ..t }, out[j]) by {
        lemma_row(q, t, x, tuple, j);
    }
    assert(bare_rows(rows_of(tuple, o)) =~= out);
    assert(expansion(q, t, x, tuple.row, vs, cs, g));
    lemma_expands(q, t, s, tuple.row, vs, cs, g);
}

/// The columns of the lists are asked of the columns before them and not of the rows.
proof fn lemma_same_listed(was: Tabled, before: Tabled, x: Expand, n: nat)
    requires
        was.columns == before.columns,
    ensures
        listed_columns(was, x, n) == listed_columns(before, x, n),
    decreases n,
{
    if 0 < n <= x.lists@.len() {
        lemma_same_listed(was, before, x, (n - 1) as nat);
    }
}

/// What the stage makes has the columns of its shape.
pub(in crate::kql) proof fn lemma_same_expand(
    q: Asked,
    was: Tabled,
    before: Tabled,
    stage: Stage,
    x: Expand,
)
    requires
        stage.is == Does::Expand(x),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, stage), after_stage(q, before, stage));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    lemma_same_listed(was, before, x, x.lists@.len());
}

// ------------------------------------------------------------------ all rows
/// What each row gives.
spec fn given(rows: Tuples, x: Expand) -> spec_fn(int) -> Fate<Seq<Record>> {
    |i: int| Ok::<Seq<Record>, Stop>(bare_rows(rows_of(rows[i], opening(x))))
}

/// The rows of the node are those of each row in turn.
proof fn lemma_in_turn(rows: Tuples, x: Expand, n: nat)
    requires
        n <= rows.len(),
    ensures
        each_row(n, given(rows, x)) == Ok::<Seq<Record>, Stop>(
            bare_rows(spread(rows.take(n as int), opening(x))),
        ),
    decreases n,
{
    let o = opening(x);
    if n == 0 {
        assert(rows.take(0) =~= Seq::empty());
        node::lemma_spread_none(o);
        assert(bare_rows(Seq::<Tuple>::empty()) =~= Seq::<Record>::empty());
    } else {
        let m = n - 1;
        lemma_in_turn(rows, x, m as nat);
        assert(rows.take(n as int) =~= rows.take(m).push(rows[m]));
        node::lemma_spread_push(rows.take(m), o, rows[m]);
        assert(bare_rows(spread(rows.take(m), o) + rows_of(rows[m], o)) =~= bare_rows(
            spread(rows.take(m), o),
        ) + bare_rows(rows_of(rows[m], o)));
    }
}

/// So they have their texts.
proof fn lemma_all_fit(q: Asked, u: Tabled, rows: Tuples, x: Expand, n: nat)
    requires
        n <= rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> all_fit(
                q,
                u,
                bare_rows(rows_of(#[trigger] rows[i], opening(x))),
            ),
    ensures
        all_fit(q, u, bare_rows(spread(rows.take(n as int), opening(x)))),
    decreases n,
{
    let o = opening(x);
    if n == 0 {
        assert(rows.take(0) =~= Seq::empty());
        node::lemma_spread_none(o);
    } else {
        let m = n - 1;
        lemma_all_fit(q, u, rows, x, m as nat);
        assert(rows.take(n as int) =~= rows.take(m).push(rows[m]));
        node::lemma_spread_push(rows.take(m), o, rows[m]);
        let (a, b) = (bare_rows(spread(rows.take(m), o)), bare_rows(rows_of(rows[m], o)));
        assert(bare_rows(spread(rows.take(m), o) + rows_of(rows[m], o)) =~= a + b);
        assert forall|i: int| 0 <= i < (a + b).len() implies fits_row(
            q,
            u,
            #[trigger] (a + b)[i],
        ) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// What the stage makes of a table that is covered.
proof fn lemma_is(q: Asked, t: Tabled, s: Stage, x: Expand)
    requires
        s.is matches Does::Expand(of) && of == x,
        covers_expand(q, t, x),
    ensures
        well_listed(t, x),
        expanded(q, t, s).columns == expanded_columns(t, x, x.lists@.len()),
        expanded(q, t, s).may == then(t.may, expand_rows(q, t, s)),
        expanded(q, t, s).open == t.open,
        expanded(q, t, s).stored == t.stored,
        expanded(q, t, s).given == t.given,
{
    assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(
        t,
        (#[trigger] x.lists@[k]).0,
    ) is Some && match x.lists@[k].0.gives {
        Gives::Named(_, Some(_)) | Gives::Unnamed(_) => true,
        _ => false,
    } by {
        assert(is_list(t.columns, x.lists@[k]));
    }
}

/// Such a plan gives the rows that the stage allows, at one place.
proof fn lemma_spread_here(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        covers_expand(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        p matches means_as::Plan::Expand { input, columns, index, missing, empty, maps }
            && gives_so(q, t, w, *input, at.part(0)) && columns == opening(x).columns && index
            == index_of(x) && missing == means_as::Choice::Set(DropKeep::Keep) && empty
            == means_as::Choice::Set(DropKeep::Drop) && maps == means_as::Choice::Set(
            Maps::Entries,
        ),
    ensures
        gives_so(q, expanded(q, t, s), w, p, at),
{
    lemma_is(q, t, s, x);
    let u = expanded(q, t, s);
    let input = p->Expand_input;
    match table(w, *input, at.part(0)) {
        Err(stop) => {
            node::lemma_expand_stops(w, p, at, stop);
            let f = Err::<Seq<Record>, Stop>(stop);
            assert((t.may)(f));
            assert(then(t.may, expand_rows(q, t, s))(f));
        },
        Ok(rows) => {
            node::lemma_expand_tells(w, p, at, rows);
            let o = opening(x);
            assert(table(w, p, at) == Ok::<Tuples, Stop>(spread(rows, o)));
            let before = bare_rows(rows);
            assert forall|i: int| 0 <= i < rows.len() implies expands(
                q,
                t,
                s,
                before[i],
                #[trigger] given(rows, x)(i),
            ) && all_fit(
                q,
                Tabled { columns: expanded_columns(t, x, x.lists@.len()), ..t },
                bare_rows(rows_of(rows[i], o)),
            ) by {
                assert(fits_row(q, t, before[i]));
                assert(!disagree(x, before[i]));
                lemma_one_row(q, t, s, x, rows[i]);
            }
            let f = Ok::<Seq<Record>, Stop>(bare_rows(spread(rows, o)));
            assert(rows.take(rows.len() as int) =~= rows);
            lemma_in_turn(rows, x, rows.len());
            assert(picks(before.len(), expand_at(q, t, s, before), given(rows, x), f));
            assert(row_by_row(before.len(), expand_at(q, t, s, before))(f));
            assert((t.may)(Ok::<Seq<Record>, Stop>(before)));
            assert(then(t.may, expand_rows(q, t, s))(f));
            assert forall|i: int| 0 <= i < rows.len() implies all_fit(
                q,
                u,
                bare_rows(rows_of(#[trigger] rows[i], o)),
            ) by {
                assert(given(rows, x)(i) is Ok);
                let made = bare_rows(rows_of(rows[i], o));
                let same = Tabled { columns: expanded_columns(t, x, x.lists@.len()), ..t };
                assert(all_fit(q, same, made));
                assert forall|j: int| 0 <= j < made.len() implies fits_row(
                    q,
                    u,
                    #[trigger] made[j],
                ) by {
                    assert(fits_row(q, same, made[j]));
                }
            }
            lemma_all_fit(q, u, rows, x, rows.len());
        },
    }
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_spread_plan(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    named: Seq<(Text, formal::Json)>,
    from: Table,
    to: Table,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        covers_expand(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        is_spread(from, to, x),
        gives(from.plan.formal(), named, q, t),
    ensures
        gives(to.plan.formal(), named, q, expanded(q, t, s)),
{
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
    let pairs = choose|pairs: Seq<(String, String)>| #[trigger]
        are_pairs(pairs, x) && is_node(r, "expand"@, members(j, pairs, index_of(x)));
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && bare(at) implies #[trigger] gives_so(
        q,
        expanded(q, t, s),
        w,
        p,
        at,
    ) by {
        lemma_read(r, j, pairs, x, p);
        if let means_as::Plan::Expand { input, .. } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            lemma_spread_here(q, t, s, x, w, p, at);
        }
    }
}

/// What the lowering of `mv-expand` makes is such a plan of the table it had.
pub(in crate::kql) proof fn lemma_spread(k: Kql, from: Table, to: Table, x: Expand, s: Stage)
    requires
        s.is matches Does::Expand(of) && of == x,
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_spread(from, to, x),
    ensures
        walks_stage(k, from, k, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        k,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        let u = expanded(q, t, s);
        lemma_is(q, t, s, x);
        lemma_columns(t, x, x.lists@.len());
        assert(after_stage(q, t, s) == u);
        assert(at_work(k, to, q, u));
        if stands(k, from, q, t) {
            lemma_spread_plan(q, t, s, x, k.s.named(), from, to);
        }
    }
}

/// A `dynamic` column by its name alone is covered.
proof fn check_a_column_is_covered(q: Asked, t: Tabled, x: Expand, name: Text)
    requires
        !x.copied && !x.as_arrays && x.limit is None && x.index is None,
        x.lists@.len() == 1 && x.lists@[0].1 is None,
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing && n.text@ == name,
        found(t.columns, name) == Some(Type::Dyn),
        doubled(name) == name,
    ensures
        covers_expand(q, t, x),
{
    assert(is_list(t.columns, x.lists@[0]));
}

} // verus!
