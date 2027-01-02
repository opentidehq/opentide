//! `mv-expand` (#5243): the lowering of the stage makes a row for each element of the lists,
//! as KQL's meaning says.
//!
//! Covered are `dynamic` columns of the table by their names, each under its own name or a new
//! one, with a column for the number of each element or none, and no more elements of each row
//! than a limit that the query writes. None of them may be a copy of
//! another column ([`super::copies::mark_copied`]): the lowering then reads the list of that
//! one. Where elements are asked as a type, the lowering writes another plan, which `kql::kept`
//! covers ([`are_plain_lists`] tells the two apart). The claim here takes casts only where no
//! element is itself a list of one ([`no_list_of_one`]), as of a `split` (`kql::computed`).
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
use opentide_semantics::value::{Record, Text, Value, column, holds, one, over, with};
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

use super::Kql;
use super::abreast::{fate_of, lemma_drop_here};
use super::cast::{
    are_casts, cast_names, cast_row, casts, casts_in, cells_cast, column_cast, from, index_apart,
    is_cast, is_cast_of, lemma_cast_row_is, lemma_element_there, lemma_in_two, lemma_name_at,
    lemma_never_a_row, lemma_values, named as with_names, names_apart,
};
use super::cut::{keeps_so_many, lemma_written_count, written_count};
use super::extended::{always_there, bared, lemma_bare_each, lemma_set_fits, lemma_stays};
use super::frame::known;
use super::hidden::{hidden, lemma_dropped, lemma_hidden_plain, lemma_none_listed};
use super::limited::{asks_before, lemma_limit_tells};
use super::meaning::tables::expanded::{
    as_it_is, as_named, elements, expand_at, expand_of, expand_rows, expanded, expanded_columns,
    expanded_row, expands, expansion, is_unnamed, list_name, list_values, listed_columns,
    listed_row, longest as longest_meant, names_once, own_name, placed, rows_expanded,
    typed_element, typed_somewhere, well_listed,
};
use super::meaning::tables::rows::{has_column, picks, row_by_row, set_column, then};
use super::meaning::tables::shapes::shape_step;
use super::meaning::tables::{after, count_of, on_row};
use super::meaning::values::asks;
use super::meaning::values::{held_as, reading};
use super::meaning::{self, Asked, Tabled, found, kept_as, loose};
use super::sourced::lemma_map_read;
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, runs, sees, stands, stood, walks_stage,
};
use super::tree::{Does, Expand, Expr, Gives, Item, Says, Stage, Stands};
use super::types::{Table, Type};
use crate::cql::flow::maps::lemma_drops;
use crate::esql::value::doubled;
use crate::form::{Predicate, Term, Value as _};
use crate::made::nodes::{each_two, is_node, lemma_expand_says, lemma_two_names};
use crate::made::{Reads as _, each, each_pair, says, says_plan, says_term};
use crate::profile::RowsSay;
use crate::told::alike;
use crate::told::expanded::{
    self as node, Opening, cell, count, count_all, element_at, limited, lists_of, row_at, rows_of,
    set_at, spread,
};
use crate::told::outcomes::{self, comes, worth_any};
use crate::told::plans::lemma_node;
use crate::told::rows::{lemma_each_row_alike, lemma_map_each, mapped, set_fates, set_on};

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

/// Whether a list is a `dynamic` column by its name, and the type that its elements are asked as
/// is known.
pub(in crate::kql) open spec fn is_list(
    columns: Seq<(Text, Type)>,
    of: (Item, Option<Type>),
) -> bool {
    &&& list_of(of.0) matches Some(c) && found(columns, c) == Some(Type::Dyn)
    &&& of.1 != Some(Type::Unknown)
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
    &&& x.limit is Some ==> keeps_so_many(x.limit)
    &&& x.lists@.len() > 0
    &&& some_lists(columns, x, x.lists@.len())
}

/// Whether the elements of no list are asked as a type.
pub(in crate::kql) open spec fn none_cast(x: Expand) -> bool {
    forall|k: int| 0 <= k < x.lists@.len() ==> !is_cast(#[trigger] x.lists@[k])
}

/// Whether the lowering expands the columns alone. Of elements that are asked as a type it keeps
/// the list beside them, which tells a list of one (#6022), and `kql::kept` says what that gives.
pub(in crate::kql) open spec fn are_plain_lists(columns: Seq<(Text, Type)>, x: Expand) -> bool {
    are_lists(columns, x) && none_cast(x)
}

/// The value that the `k`th list holds in a row.
pub(in crate::kql) open spec fn held(x: Expand, row: Record, k: int) -> Value {
    column(Value::Map(row), list_of(x.lists@[k].0)->0)
}

/// Whether no element of a list that is asked as a type is itself a list of one. KQL gives null
/// for one (#6022), and the expansion alone gives what is in it.
pub(in crate::kql) open spec fn no_list_of_one(x: Expand, row: Record) -> bool {
    forall|k: int, j: int|
        #![trigger elements(held(x, row, k), false)[j]]
        0 <= k < x.lists@.len() && is_cast(x.lists@[k]) && 0 <= j < elements(
            held(x, row, k),
            false,
        ).len() ==> one(elements(held(x, row, k), false)[j]) == elements(held(x, row, k), false)[j]
}

/// Whether the names that the stage gives are ones that a module has as they are, and the
/// number's is no column's and no list's. Of the number's name that is always so of the expand
/// that the meaning and the lowering place ([`super::placed`]), whatever the query writes.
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
            ==> no_list_of_one(x, #[trigger] rows[i])
    &&& texts_there(q, t, x)
    &&& hides(x) ==> none_hidden(t, x)
}

/// Whether the lowering numbers the elements for the limit alone.
pub(in crate::kql) open spec fn hides(x: Expand) -> bool {
    x.limit is Some && x.index is None
}

/// Whether nothing has the name under which it does, neither a column nor a row.
pub(in crate::kql) open spec fn none_hidden(t: Tabled, x: Expand) -> bool {
    &&& !has_column(t.columns, hidden())
    &&& forall|k: int| 0 <= k < x.lists@.len() ==> name_of((#[trigger] x.lists@[k]).0) != hidden()
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() ==> !holds(
            #[trigger] rows[i],
            hidden(),
        )
}

/// Whether an element that is asked as a `string` is always there.
pub(in crate::kql) open spec fn texts_there(q: Asked, t: Tabled, x: Expand) -> bool {
    forall|k: int, row: Record, el: Value|
        #![trigger x.lists@[k], typed_element(on_row(q, t, row), Type::Str, el)]
        0 <= k < x.lists@.len() && x.lists@[k].1 == Some(Type::Str) ==> always_there(
            typed_element(on_row(q, t, row), Type::Str, el),
        )
}

/// Lists that are columns by their names, no two of one, have each a name of its own.
pub(in crate::kql) proof fn lemma_lists_once(
    columns: Seq<(Text, Type)>,
    there: Seq<(Text, Type)>,
    x: Expand,
)
    requires
        some_lists(columns, x, x.lists@.len()),
    ensures
        names_once(there, x),
{
    reveal(names_once);
    assert forall|k: int| 0 <= k < x.lists@.len() implies !is_unnamed(
        there,
        (#[trigger] x.lists@[k]).0,
    ) && own_name(there, x.lists@[k].0) == Some(name_of(x.lists@[k].0)) by {
        assert(is_list(columns, x.lists@[k]));
    }
}

// ------------------------------------------------------------------ what the lowering makes
/// Whether a pair has the column that a list is and the name of its elements.
pub(in crate::kql) open spec fn makes(pair: (String, String), it: Item) -> bool {
    &&& list_of(it) matches Some(c) && pair.0@ == c
    &&& pair.1@ == name_of(it)
}

/// Whether these are the pairs of all lists.
pub(in crate::kql) open spec fn are_pairs(pairs: Seq<(String, String)>, x: Expand) -> bool {
    &&& pairs.len() == x.lists@.len()
    &&& forall|k: int| 0 <= k < pairs.len() ==> makes(#[trigger] pairs[k], x.lists@[k].0)
}

/// The type of a list's column.
pub(in crate::kql) open spec fn asked_as(to: Option<Type>) -> Type {
    match to {
        Some(to) => to,
        None => Type::Dyn,
    }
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
            asked_as(x.lists@[k - 1].1),
        )
    }
}

/// They are the same whatever else the expand says.
pub(in crate::kql) proof fn lemma_spread_columns_alone(
    columns: Seq<(Text, Type)>,
    x: Expand,
    y: Expand,
    k: nat,
)
    requires
        x.lists == y.lists,
    ensures
        spread_columns(columns, x, k) == spread_columns(columns, y, k),
    decreases k,
{
    if k > 0 {
        lemma_spread_columns_alone(columns, x, y, (k - 1) as nat);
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

/// Whether a plan is read as a filter of another by this test.
pub(in crate::kql) open spec fn is_filter(
    to: formal::Json,
    from: formal::Json,
    of: Predicate,
) -> bool {
    forall|p: means_as::Plan| #[trigger]
        says_plan(to, p) ==> (p matches means_as::Plan::Filter { input, condition } && says_plan(
            from,
            *input,
        ) && says(of.formal(), condition))
}

/// Whether a plan is the node of the stage over another, and the test on the number of each
/// element where there is a limit.
pub(in crate::kql) open spec fn spreads_all(
    from: formal::Json,
    to: formal::Json,
    pairs: Seq<(String, String)>,
    x: Expand,
) -> bool {
    match limit_of(x) {
        None => is_node(to, "expand"@, members(from, pairs, index_of(x))),
        Some(n) => exists|all: formal::Json, of: Predicate| #[trigger]
            is_node(all, "expand"@, members(from, pairs, index_of(x))) && #[trigger] is_filter(
                to,
                all,
                of,
            ) && index_of(x) is Some && asks_before(of, index_of(x)->0, n as i64),
    }
}

/// Whether a plan has a row for each element of the lists of another, and then the elements that
/// are asked as a type as that.
pub(in crate::kql) open spec fn spreads(
    from: formal::Json,
    to: formal::Json,
    pairs: Seq<(String, String)>,
    then: Seq<(String, Term)>,
    x: Expand,
) -> bool {
    if then.len() == 0 {
        spreads_all(from, to, pairs, x)
    } else {
        exists|mid: formal::Json| #[trigger]
            spreads_all(from, mid, pairs, x) && is_node(
                to,
                "map"@,
                seq![("input"@, mid), ("set"@, each_pair(then))],
            )
    }
}

/// Whether a plan is that for some pairs and some casts.
pub(in crate::kql) open spec fn is_planned(
    from: formal::Json,
    to: formal::Json,
    x: Expand,
    rows: RowsSay,
) -> bool {
    exists|pairs: Seq<(String, String)>, then: Seq<(String, Term)>| #[trigger]
        are_pairs(pairs, x) && #[trigger] are_casts(then, x, rows, x.lists@.len()) && spreads(
            from,
            to,
            pairs,
            then,
            x,
        )
}

/// The stage with a column for the number of each element.
pub(in crate::kql) open spec fn with_number(x: Expand, index: String) -> Expand {
    Expand { index: Some(index), ..x }
}

/// Whether a plan is the lowering of the stage over another: where only a limit needs the number
/// of each element, that has a column of its own, which is taken away again.
pub(in crate::kql) open spec fn is_spread_plan(
    from: formal::Json,
    to: formal::Json,
    x: Expand,
    rows: RowsSay,
) -> bool {
    if hides(x) {
        exists|all: formal::Json, h: String| #[trigger]
            is_planned(from, all, with_number(x, h), rows) && h@ == hidden() && is_node(
                to,
                "map"@,
                seq![("input"@, all), ("set"@, each_pair(Seq::empty())), ("drop"@, each(seq![h]))],
            )
    } else {
        is_planned(from, to, x, rows)
    }
}

/// Whether a table has a row for each element of the lists of another.
pub(in crate::kql) open spec fn is_spread(
    from: Table,
    to: Table,
    x: Expand,
    rows: RowsSay,
) -> bool {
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
    &&& is_spread_plan(from.plan.formal(), to.plan.formal(), x, rows)
}

// ------------------------------------------------------------------ the node
/// What the node is told.
pub(in crate::kql) open spec fn opening(x: Expand) -> Opening {
    Opening {
        columns: Seq::new(
            x.lists@.len(),
            |k: int| (list_of(x.lists@[k].0)->0, name_of(x.lists@[k].0)),
        ),
        index: index_of(x),
        missing: DropKeep::Keep,
        empty: DropKeep::Drop,
        maps: Maps::Entries,
        most: limit_of(x),
    }
}

/// How many elements of each row the stage takes at most.
pub(in crate::kql) open spec fn limit_of(x: Expand) -> Option<nat> {
    match x.limit {
        Some(e) => Some(written_count(e)->0 as nat),
        None => None,
    }
}

/// What the node itself is told: a limit is a filter over it.
pub(in crate::kql) open spec fn told(x: Expand) -> Opening {
    Opening { most: None, ..opening(x) }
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
    lemma_read_node(j, from, pairs, index_of(x), p);
    if let means_as::Plan::Expand { columns, .. } = p {
        assert(columns =~= opening(x).columns) by {
            assert forall|k: int| 0 <= k < pairs.len() implies (pairs[k].0@, pairs[k].1@)
                == #[trigger] opening(x).columns[k] by {
                assert(makes(pairs[k], x.lists@[k].0));
            }
        }
    }
}

/// The same whatever the pairs are.
pub(in crate::kql) proof fn lemma_read_node(
    j: formal::Json,
    from: formal::Json,
    pairs: Seq<(String, String)>,
    index_name: Option<Text>,
    p: means_as::Plan,
)
    requires
        says_plan(j, p),
        is_node(j, "expand"@, members(from, pairs, index_name)),
    ensures
        p matches means_as::Plan::Expand { input, columns, index, missing, empty, maps }
            && says_plan(from, *input) && columns == Seq::new(
            pairs.len(),
            |k: int| (pairs[k].0@, pairs[k].1@),
        ) && index == index_name && missing == means_as::Choice::Set(DropKeep::Keep) && empty
            == means_as::Choice::Set(DropKeep::Drop) && maps == means_as::Choice::Set(
            Maps::Entries,
        ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("columns");
    reveal_strlit("index");
    reveal_strlit("missing");
    reveal_strlit("empty");
    reveal_strlit("maps");
    let all = members(from, pairs, index_name);
    assert("node"@[0] == 'n' && "input"@[1] == 'n' && "index"@[2] == 'd' && "input"@[2] == 'p'
        && "columns"@[0] == 'c' && "missing"@[0] == 'm' && "missing"@.len() == 7 && "maps"@.len()
        == 4 && "empty"@[0] == 'e');
    lemma_node(j, "expand"@, all);
    assert(all[0].0 == "input"@ && all[1].0 == "columns"@);
    let n = if index_name is Some {
        3int
    } else {
        2int
    };
    assert(all[n].0 == "missing"@ && all[n + 1].0 == "empty"@ && all[n + 2].0 == "maps"@);
    if index_name is Some {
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
        assert(columns =~= Seq::new(pairs.len(), |k: int| (pairs[k].0@, pairs[k].1@)));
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
pub(in crate::kql) open spec fn meant_lists(x: Expand, row: Record) -> Seq<Seq<Value>> {
    Seq::new(x.lists@.len(), |k: int| elements(held(x, row, k), x.as_arrays))
}

/// The elements of a list are the same, but that a column which is not there has one that is
/// null.
pub(in crate::kql) proof fn lemma_one_list(x: Expand, t: Tuple, k: int)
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
    assert(o.columns[k].0 == list_of(x.lists@[k].0)->0);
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
    ensures
        longest_meant(meant_lists(x, t.row), None) == count_all(t, opening(x)),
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
    } else if node::some_missing(t, o) {
        let c = choose|c: int|
            0 <= c < o.columns.len() && (#[trigger] cell(t, o.columns[c].0)) is Missing;
        lemma_one_list(x, t, c);
        assert(a[c].len() == 1);
        if m > 1 {
            let d = choose|d: int| 0 <= d < a.len() && (#[trigger] a[d]).len() == m;
            assert(b[d].len() == 0);
        }
    } else {
        if m > 0 {
            let d = choose|d: int| 0 <= d < a.len() && (#[trigger] a[d]).len() == m;
            lemma_one_list(x, t, d);
            assert(b[d].len() == 0);
            assert(cell(t, o.columns[d].0) is Missing);
        }
    }
}

/// And no more than the limit.
proof fn lemma_as_many_of(q: Asked, x: Expand, t: Tuple)
    requires
        q.columns.len() == 0,
        x.lists@.len() > 0,
        !x.as_arrays,
        x.limit is Some ==> keeps_so_many(x.limit),
    ensures
        longest_meant(meant_lists(x, t.row), count_of(q, x.limit)) == count(t, opening(x)),
{
    lemma_as_many(x, t);
    if let Some(e) = x.limit {
        lemma_written_count(q, e);
    }
}

/// What the lists of a row come to.
pub(in crate::kql) open spec fn values_held(x: Expand, row: Record) -> Seq<Fate<Value>> {
    Seq::new(x.lists@.len(), |k: int| Ok::<Value, Stop>(held(x, row, k)))
}

/// What their elements do.
pub(in crate::kql) open spec fn cells_held(x: Expand, t: Tuple) -> Seq<Seq<Fate<Value>>> {
    Seq::new(x.lists@.len(), |k: int| column_held(x, t, k))
}

pub(in crate::kql) open spec fn column_held(x: Expand, t: Tuple, k: int) -> Seq<Fate<Value>> {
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
        meaning::value(on_row(q, t, row), e)(Ok(column(Value::Map(row), column_of(e)->0))),
{
    let here = on_row(q, t, row);
    let c = column_of(e)->0;
    let v = column(Value::Map(row), c);
    assert(kept_as(here.stored, c) == c);
    assert(meaning::value(here, e) == meaning::plain(here, e));
    assert(meaning::plain(here, e) == meaning::read(here, c, Type::Dyn));
    assert(reading(v, false, v));
    assert(crate::told::outcomes::just(v)(Ok::<Value, Stop>(v)));
    assert(held_as(v, Type::Dyn)(Ok::<Value, Stop>(v)));
}

/// The columns are those of the meaning.
pub(in crate::kql) proof fn lemma_columns(t: Tabled, x: Expand, k: nat)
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

/// The names are apart.
pub(in crate::kql) proof fn lemma_apart(t: Tabled, x: Expand)
    requires
        are_lists(t.columns, x),
        names_well(t, x),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        names_apart(t, x),
        index_apart(x),
{
    assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(t, (#[trigger] x.lists@[k]).0)
        == Some(name_of(x.lists@[k].0)) && doubled(name_of(x.lists@[k].0)) == name_of(
        x.lists@[k].0,
    ) by {
        assert(is_list(t.columns, x.lists@[k]));
    }
}

/// The row with its first `k` lists set is the node's.
proof fn lemma_listed(t: Tabled, x: Expand, tuple: Tuple, j: int, k: nat)
    requires
        k <= x.lists@.len(),
        0 <= j < count(tuple, opening(x)),
        names_apart(t, x),
    ensures
        listed_row(t, x, tuple.row, cells_held(x, tuple), j, k) == over(
            tuple.row,
            set_at(tuple, opening(x), j).take(k as int),
        ),
    decreases k,
{
    let all = set_at(tuple, opening(x), j);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_listed(t, x, tuple, j, m);
        let it = x.lists@[m as int];
        let name = name_of(it.0);
        assert(list_name(t, it.0) == Some(name));
        let v = element_at(lists_of(tuple, opening(x))[m as int], j);
        assert(cells_held(x, tuple)[m as int] == column_held(x, tuple, m as int));
        assert(cells_held(x, tuple)[m as int][j] == Ok::<Value, Stop>(v));
        assert(all[m as int] == (name, v));
        assert(all.take(k as int).drop_last() =~= all.take(m as int));
        assert(all.take(k as int).last() == all[m as int]);
    } else {
        assert(all.take(0) =~= Seq::empty());
    }
}

/// The row with its number too.
proof fn lemma_row(t: Tabled, x: Expand, tuple: Tuple, j: int)
    requires
        0 <= j < count(tuple, opening(x)),
        names_apart(t, x),
        index_apart(x),
    ensures
        expanded_row(t, x, tuple.row, cells_held(x, tuple), j, x.lists@.len()) == row_at(
            tuple,
            opening(x),
            j,
        ).row,
{
    let n = x.lists@.len();
    let all = set_at(tuple, opening(x), j);
    lemma_listed(t, x, tuple, j, n);
    assert(all.take(n as int) =~= all);
}

/// Whether the elements at a place have their texts.
spec fn cells_fit(x: Expand, cs: Seq<Seq<Fate<Value>>>, j: int) -> bool {
    forall|k: int|
        0 <= k < x.lists@.len() && (#[trigger] x.lists@[k]).1 == Some(Type::Str) ==> !(one(
            cs[k][j]->Ok_0,
        ) is Missing)
}

/// The row with its first `k` lists set has its texts.
proof fn lemma_listed_fits(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
)
    requires
        k <= x.lists@.len(),
        names_apart(t, x),
        fits_row(q, t, row),
        cells_fit(x, cs, j),
    ensures
        fits_row(
            q,
            Tabled { columns: listed_columns(t, x, k), ..t },
            listed_row(t, x, row, cs, j, k),
        ),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_listed_fits(q, t, x, row, cs, j, m);
        let it = x.lists@[m as int];
        lemma_set_fits(
            q,
            Tabled { columns: listed_columns(t, x, m), ..t },
            Tabled { columns: listed_columns(t, x, k), ..t },
            listed_row(t, x, row, cs, j, m),
            name_of(it.0),
            asked_as(it.1),
            cs[m as int][j]->Ok_0,
        );
    }
}

/// The row with its number too.
proof fn lemma_row_fits(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
)
    requires
        names_apart(t, x),
        index_apart(x),
        fits_row(q, t, row),
        cells_fit(x, cs, j),
    ensures
        fits_row(
            q,
            Tabled { columns: expanded_columns(t, x, x.lists@.len()), ..t },
            expanded_row(t, x, row, cs, j, x.lists@.len()),
        ),
{
    let n = x.lists@.len();
    lemma_listed_fits(q, t, x, row, cs, j, n);
    if let Some(index) = x.index {
        lemma_set_fits(
            q,
            Tabled { columns: listed_columns(t, x, n), ..t },
            Tabled { columns: expanded_columns(t, x, n), ..t },
            listed_row(t, x, row, cs, j, n),
            index@,
            Type::Long,
            Value::Int(j),
        );
    }
}

/// The element of a list at a place, as the meaning has it.
pub(in crate::kql) open spec fn meant_element(x: Expand, row: Record, k: int, j: int) -> Value {
    let list = meant_lists(x, row)[k];
    if j < list.len() {
        list[j]
    } else {
        Value::Missing
    }
}

/// The element of a list at a place as it stands in the row that has the elements, before the
/// casts: of a list that is asked as a type the element itself, and of any other what the node
/// gives.
pub(in crate::kql) open spec fn standing(x: Expand, row: Record, k: int, j: int) -> Value {
    if is_cast(x.lists@[k]) {
        meant_element(x, row, k, j)
    } else {
        one(meant_element(x, row, k, j))
    }
}

/// Those of the first `many` places of each list.
pub(in crate::kql) open spec fn cells_stand(x: Expand, row: Record, many: nat) -> Seq<
    Seq<Fate<Value>>,
> {
    Seq::new(x.lists@.len(), |k: int| column_stands(x, row, many, k))
}

pub(in crate::kql) open spec fn column_stands(x: Expand, row: Record, many: nat, k: int) -> Seq<
    Fate<Value>,
> {
    Seq::new(many, |j: int| Ok::<Value, Stop>(standing(x, row, k, j)))
}

/// The row at a place that has the elements as they stand.
pub(in crate::kql) open spec fn stand_row(t: Tabled, x: Expand, tuple: Tuple, j: int) -> Record {
    expanded_row(
        t,
        x,
        tuple.row,
        cells_stand(x, tuple.row, count(tuple, opening(x))),
        j,
        x.lists@.len(),
    )
}

/// Where no element that is asked as a type is a list of one, that is the node's row.
proof fn lemma_stands_at(t: Tabled, x: Expand, tuple: Tuple, j: int)
    requires
        0 <= j < count(tuple, opening(x)),
        !x.as_arrays,
        no_list_of_one(x, tuple.row),
        names_apart(t, x),
        index_apart(x),
    ensures
        stand_row(t, x, tuple, j) == row_at(tuple, opening(x), j).row,
{
    let many = count(tuple, opening(x));
    let (a, b) = (cells_stand(x, tuple.row, many), cells_held(x, tuple));
    assert forall|k: int| 0 <= k < x.lists@.len() implies #[trigger] a[k] == b[k] by {
        assert(a[k] == column_stands(x, tuple.row, many, k));
        assert(b[k] == column_held(x, tuple, k));
        assert forall|i: int| 0 <= i < many implies #[trigger] a[k][i] == b[k][i] by {
            lemma_cells(x, tuple, k, i);
            assert(b[k] == cells_held(x, tuple)[k]);
            if is_cast(x.lists@[k]) {
                assert(meant_lists(x, tuple.row)[k] == elements(held(x, tuple.row, k), false));
            }
        }
        assert(a[k] =~= b[k]);
    }
    assert(a =~= b);
    lemma_row(t, x, tuple, j);
}

/// The node has each element as one value.
pub(in crate::kql) proof fn lemma_cells(x: Expand, t: Tuple, k: int, j: int)
    requires
        0 <= k < x.lists@.len(),
        0 <= j < count(t, opening(x)),
        !x.as_arrays,
    ensures
        cells_held(x, t)[k][j] == Ok::<Value, Stop>(one(meant_element(x, t.row, k, j))),
{
    lemma_one_list(x, t, k);
    assert(cells_held(x, t)[k] == column_held(x, t, k));
}

/// Whether `g` is what a row expands to where each list is the column as the row has it.
pub(in crate::kql) open spec fn held_row(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    g: Fate<Seq<Record>>,
) -> bool {
    exists|cs: Seq<Seq<Fate<Value>>>| #[trigger] expansion(q, t, x, row, values_held(x, row), cs, g)
}

/// Whether `g` is that of the row with this number.
pub(in crate::kql) open spec fn held_at(
    q: Asked,
    t: Tabled,
    x: Expand,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool {
    |i: int, g: Fate<Seq<Record>>| held_row(q, t, x, rows[i], g)
}

/// What the stage makes of rows so, row by row.
pub(in crate::kql) open spec fn held_rows(q: Asked, t: Tabled, x: Expand) -> spec_fn(
    Seq<Record>,
) -> meaning::tables::rows::Rows {
    |rows: Seq<Record>| row_by_row(rows.len(), held_at(q, t, x, rows))
}

/// What the lowering gives of `dynamic` columns: what the meaning allows, and no more than it
/// does of each list as the row has it, where the meaning lets a list of one be its element too.
pub(in crate::kql) open spec fn held_table(q: Asked, t: Tabled, x: Expand) -> Tabled {
    Tabled {
        columns: expanded_columns(t, x, x.lists@.len()),
        may: then(t.may, held_rows(q, t, x)),
        ..t
    }
}

/// Whether the terms of a row that has the elements come to what their types ask.
pub(in crate::kql) open spec fn casts_here(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    fates: Seq<Fate<Value>>,
) -> bool {
    &&& fates.len() == casts_in(x, x.lists@.len())
    &&& forall|k: int, el: Value|
        #![trigger x.lists@[k], typed_somewhere(q, t, asked_as(x.lists@[k].1), el)]
        0 <= k < x.lists@.len() && is_cast(x.lists@[k]) && column(
            Value::Map(row),
            name_of(x.lists@[k].0),
        ) == el ==> typed_somewhere(q, t, asked_as(x.lists@[k].1), el)(
            fates[casts_in(x, k as nat) as int],
        )
}

/// The elements of a row, those asked as a type as their terms make them, are ones that the
/// meaning allows.
proof fn lemma_cast_cells(
    q: Asked,
    t: Tabled,
    x: Expand,
    tuple: Tuple,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    k: int,
    j: int,
)
    requires
        0 <= k < x.lists@.len(),
        0 <= j < count(tuple, opening(x)),
        names_apart(t, x),
        index_apart(x),
        opentide_semantics::value::in_order(tuple.row),
        casts_here(q, t, x, stand_row(t, x, tuple, j), fates(j)),
    ensures
        ({
            let el = meant_element(x, tuple.row, k, j);
            let raw = cells_stand(x, tuple.row, count(tuple, opening(x)));
            let f = cells_cast(x, raw, fates)[k][j];
            match x.lists@[k].1 {
                Some(to) => typed_somewhere(q, t, to, el)(f),
                None => as_it_is(el)(f),
            }
        }),
{
    let many = count(tuple, opening(x));
    let raw = cells_stand(x, tuple.row, many);
    let el = meant_element(x, tuple.row, k, j);
    lemma_element_there(t, x, tuple.row, raw, j, k);
    super::united::lemma_one_twice(el);
    assert(raw[k] == column_stands(x, tuple.row, many, k));
    assert(cells_cast(x, raw, fates)[k] == column_cast(x, raw, fates, k));
    if !is_cast(x.lists@[k]) {
        if let Some(to) = x.lists@[k].1 {
            assert(typed_element(on_row(q, t, tuple.row), to, el)(raw[k][j]));
        }
    } else {
        assert(x.lists@[k].1 == Some(asked_as(x.lists@[k].1)));
    }
}

/// An element that is asked as a `string` is there.
proof fn lemma_text_there(q: Asked, t: Tabled, x: Expand, k: int, el: Value, f: Fate<Value>)
    requires
        texts_there(q, t, x),
        0 <= k < x.lists@.len(),
        x.lists@[k].1 == Some(Type::Str),
        typed_somewhere(q, t, Type::Str, el)(f),
        f is Ok,
    ensures
        !(one(f->Ok_0) is Missing),
{
    let row = choose|row: Record| #[trigger] typed_element(on_row(q, t, row), Type::Str, el)(f);
    let may = typed_element(on_row(q, t, row), Type::Str, el);
    assert(x.lists@[k].1 == Some(Type::Str));
    assert(always_there(may));
    assert(may(Ok::<Value, Stop>(f->Ok_0)));
}

/// What a row gives is what the meaning allows of it.
proof fn lemma_one_row(
    q: Asked,
    t: Tabled,
    x: Expand,
    tuple: Tuple,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        are_lists(t.columns, x),
        names_well(t, x),
        texts_there(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, tuple.row),
        forall|j: int|
            0 <= j < count(tuple, opening(x)) ==> #[trigger] g(j) == cast_row(
                x,
                stand_row(t, x, tuple, j),
                fates(j),
            ) && casts_here(q, t, x, stand_row(t, x, tuple, j), fates(j)),
    ensures
        held_row(q, t, x, tuple.row, each_row(count(tuple, opening(x)), g)),
        forall|j: int|
            0 <= j < count(tuple, opening(x)) ==> (#[trigger] g(j) matches Ok(rows) ==> all_fit(
                q,
                Tabled { columns: expanded_columns(t, x, x.lists@.len()), ..t },
                rows,
            )),
{
    let n = x.lists@.len();
    let o = opening(x);
    let (vs, raw) = (values_held(x, tuple.row), cells_stand(x, tuple.row, count(tuple, o)));
    let cs = cells_cast(x, raw, fates);
    lemma_apart(t, x);
    let lists = Seq::new(n, |k: int| elements(vs[k]->Ok_0, x.as_arrays));
    assert(lists =~= meant_lists(x, tuple.row));
    lemma_as_many_of(after(q, t), x, tuple);
    let many = count(tuple, o);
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
        assert(raw[k] == column_stands(x, tuple.row, many, k));
        assert(cs[k] == column_cast(x, raw, fates, k));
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
            assert(g(j) == cast_row(x, stand_row(t, x, tuple, j), fates(j)));
            lemma_cast_cells(q, t, x, tuple, fates, k, j);
        }
    }
    let h = rows_expanded(t, x, tuple.row, cs, n);
    assert forall|j: int| 0 <= j < many implies #[trigger] g(j) == h(j) && (g(j) matches Ok(rows)
        ==> all_fit(q, Tabled { columns: expanded_columns(t, x, n), ..t }, rows)) by {
        assert forall|k: int| 0 <= k < raw.len() implies 0 <= j < (#[trigger] raw[k]).len()
            && raw[k][j] is Ok by {
            assert(raw[k] == column_stands(x, tuple.row, many, k));
        }
        assert(g(j) == cast_row(x, stand_row(t, x, tuple, j), fates(j)));
        lemma_cast_row_is(t, x, tuple.row, raw, fates, j);
        if g(j) is Ok {
            lemma_fits_here(q, t, x, tuple, fates, j);
        }
    }
    lemma_each_row_alike(many, g, h);
    assert(expansion(q, t, x, tuple.row, vs, cs, each_row(many, h)));
    assert(expansion(q, t, x, tuple.row, values_held(x, tuple.row), cs, each_row(many, g)));
}

/// The row at a place has its texts, where nothing stops it.
proof fn lemma_fits_here(
    q: Asked,
    t: Tabled,
    x: Expand,
    tuple: Tuple,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    j: int,
)
    requires
        0 <= j < count(tuple, opening(x)),
        names_apart(t, x),
        index_apart(x),
        texts_there(q, t, x),
        fits_row(q, t, tuple.row),
        casts_here(q, t, x, stand_row(t, x, tuple, j), fates(j)),
        outcomes::in_order(fates(j)) is Ok,
    ensures
        fits_row(
            q,
            Tabled { columns: expanded_columns(t, x, x.lists@.len()), ..t },
            expanded_row(
                t,
                x,
                tuple.row,
                cells_cast(x, cells_stand(x, tuple.row, count(tuple, opening(x))), fates),
                j,
                x.lists@.len(),
            ),
        ),
{
    let n = x.lists@.len();
    let raw = cells_stand(x, tuple.row, count(tuple, opening(x)));
    let cs = cells_cast(x, raw, fates);
    lemma_values(fates(j));
    assert forall|k: int| 0 <= k < n && (#[trigger] x.lists@[k]).1 == Some(Type::Str) implies !(one(
        cs[k][j]->Ok_0,
    ) is Missing) by {
        lemma_cast_cells(q, t, x, tuple, fates, k, j);
        assert(is_cast(x.lists@[k]));
        lemma_name_at(x, k as nat, n);
        super::cast::lemma_as_many_names(x, n);
        assert(raw[k] == column_stands(x, tuple.row, count(tuple, opening(x)), k));
        assert(cs[k] == column_cast(x, raw, fates, k));
        assert(cs[k][j] == fates(j)[casts_in(x, k as nat) as int]);
        lemma_text_there(q, t, x, k, meant_element(x, tuple.row, k, j), cs[k][j]);
    }
    lemma_row_fits(q, t, x, tuple.row, cs, j);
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
    let named = as_named(before.columns, x, true);
    lemma_same_listed(was, before, named, named.lists@.len());
    assert(placed(was, x, true) == placed(before, x, true));
    lemma_same_listed(was, before, placed(before, x, true), x.lists@.len());
}

// ------------------------------------------------------------------ all rows
/// What each row of the input gives of what is made of the node's rows, which stand one input
/// row after another.
spec fn in_turn(rows: Tuples, o: Opening, g: spec_fn(int) -> Fate<Seq<Record>>) -> spec_fn(
    int,
) -> Fate<Seq<Record>> {
    |i: int| each_row(count(rows[i], o), from(g, node::before(rows, o, i)))
}

/// The node's rows in turn are those of each input row in turn.
proof fn lemma_in_turn(rows: Tuples, o: Opening, g: spec_fn(int) -> Fate<Seq<Record>>, n: nat)
    requires
        n <= rows.len(),
    ensures
        each_row(n, in_turn(rows, o, g)) == each_row(node::before(rows, o, n as int), g),
    decreases n,
{
    node::lemma_spread_at(rows, o);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_in_turn(rows, o, g, m);
        let (a, b) = (node::before(rows, o, m as int), count(rows[m as int], o));
        assert(node::before(rows, o, (m + 1) as int) == a + b);
        lemma_in_two(a, b, g);
        lemma_never_a_row(b, from(g, a));
        assert(in_turn(rows, o, g)(m as int) == each_row(b, from(g, a)));
    }
}

/// Whether what is made of the row at place `j` of the input row `i` is what the types ask of the
/// row that has the elements as they stand. The rows of all of them stand one input row after
/// another.
pub(in crate::kql) open spec fn made_at(
    q: Asked,
    t: Tabled,
    x: Expand,
    rows: Tuples,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    i: int,
    j: int,
) -> bool {
    let at = node::before(rows, opening(x), i) + j;
    let row = stand_row(t, x, rows[i], j);
    &&& g(at) == cast_row(x, row, fates(at))
    &&& casts_here(q, t, x, row, fates(at))
}

/// Rows that are made so of the elements of the input's rows are what the stage allows.
pub(in crate::kql) proof fn lemma_stand_rows(
    q: Asked,
    t: Tabled,
    x: Expand,
    rows: Tuples,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        are_lists(t.columns, x),
        names_well(t, x),
        texts_there(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        (t.may)(Ok::<Seq<Record>, Stop>(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
        forall|i: int, j: int|
            #![trigger node::placed_at(rows, opening(x), i, j)]
            0 <= i < rows.len() && 0 <= j < count(rows[i], opening(x)) ==> made_at(
                q,
                t,
                x,
                rows,
                fates,
                g,
                i,
                j,
            ),
    ensures
        (held_table(q, t, x).may)(each_row(spread(rows, opening(x)).len(), g)),
        forall|i: int|
            0 <= i < spread(rows, opening(x)).len() ==> (#[trigger] g(i) matches Ok(more)
                ==> all_fit(q, held_table(q, t, x), more)),
{
    let o = opening(x);
    let u = Tabled { columns: expanded_columns(t, x, x.lists@.len()), ..t };
    let before = bare_rows(rows);
    let pick = in_turn(rows, o, g);
    node::lemma_spread_at(rows, o);
    assert forall|i: int| 0 <= i < rows.len() implies held_row(
        q,
        t,
        x,
        before[i],
        #[trigger] pick(i),
    ) && forall|j: int|
        0 <= j < count(rows[i], o) ==> (#[trigger] from(g, node::before(rows, o, i))(j) matches Ok(
            more,
        ) ==> all_fit(q, u, more)) by {
        let a = node::before(rows, o, i);
        let (f, h) = (|j: int| fates(a + j), from(g, a));
        assert(fits_row(q, t, before[i]));
        assert forall|j: int| 0 <= j < count(rows[i], o) implies #[trigger] h(j) == cast_row(
            x,
            stand_row(t, x, rows[i], j),
            f(j),
        ) && casts_here(q, t, x, stand_row(t, x, rows[i], j), f(j)) by {
            assert(node::placed_at(rows, o, i, j));
            assert(made_at(q, t, x, rows, fates, g, i, j));
        }
        lemma_one_row(q, t, x, rows[i], f, h);
    }
    let f = each_row(rows.len(), pick);
    lemma_in_turn(rows, o, g, rows.len());
    assert(picks(before.len(), held_at(q, t, x, before), pick, f));
    assert(row_by_row(before.len(), held_at(q, t, x, before))(f));
    assert(then(t.may, held_rows(q, t, x))(f));
    node::lemma_spread_whence(rows, o);
    assert forall|k: int| 0 <= k < spread(rows, o).len() implies (#[trigger] g(k) matches Ok(more)
        ==> all_fit(q, held_table(q, t, x), more)) by {
        assert(node::from_one(rows, o, k));
        let (i, j) = choose|i: int, j: int| #[trigger]
            node::comes_from(rows, o, rows.len() as int, k, i, j) && spread(rows, o)[k] == row_at(
                rows[i],
                o,
                j,
            );
        assert(held_row(q, t, x, before[i], pick(i)));
        assert(from(g, node::before(rows, o, i))(j) == g(k));
        if let Ok(more) = g(k) {
            assert(all_fit(q, u, more));
            lemma_fit_alike(q, u, held_table(q, t, x), more);
        }
    }
}

/// Rows that are made of the node's rows as the types ask are what the stage allows.
proof fn lemma_made_rows(
    q: Asked,
    t: Tabled,
    x: Expand,
    rows: Tuples,
    fates: spec_fn(int) -> Seq<Fate<Value>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        covers_expand(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        (t.may)(Ok::<Seq<Record>, Stop>(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
        forall|i: int|
            0 <= i < spread(rows, opening(x)).len() ==> #[trigger] g(i) == cast_row(
                x,
                spread(rows, opening(x))[i].row,
                fates(i),
            ) && casts_here(q, t, x, spread(rows, opening(x))[i].row, fates(i)),
    ensures
        (held_table(q, t, x).may)(each_row(spread(rows, opening(x)).len(), g)),
        forall|i: int|
            0 <= i < spread(rows, opening(x)).len() ==> (#[trigger] g(i) matches Ok(more)
                ==> all_fit(q, held_table(q, t, x), more)),
{
    let o = opening(x);
    lemma_apart(t, x);
    node::lemma_spread_at(rows, o);
    assert forall|i: int, j: int|
        #![trigger made_at(q, t, x, rows, fates, g, i, j)]
        0 <= i < rows.len() && 0 <= j < count(rows[i], o) implies made_at(
        q,
        t,
        x,
        rows,
        fates,
        g,
        i,
        j,
    ) by {
        let a = node::before(rows, o, i);
        assert(node::placed_at(rows, o, i, j));
        assert(bare_rows(rows)[i] == rows[i].row);
        assert(no_list_of_one(x, bare_rows(rows)[i]));
        lemma_stands_at(t, x, rows[i], j);
        assert(g(a + j) == cast_row(x, spread(rows, o)[a + j].row, fates(a + j)));
    }
    lemma_stand_rows(q, t, x, rows, fates, g);
}

/// Whether rows have their texts is asked of the columns alone.
pub(in crate::kql) proof fn lemma_fit_alike(q: Asked, a: Tabled, b: Tabled, rows: Seq<Record>)
    requires
        a.columns == b.columns,
        a.stored == b.stored,
        all_fit(q, a, rows),
    ensures
        all_fit(q, b, rows),
{
    assert forall|i: int| 0 <= i < rows.len() implies fits_row(q, b, #[trigger] rows[i]) by {
        assert(fits_row(q, a, rows[i]));
    }
}

/// Some rows are each of them in turn.
pub(in crate::kql) proof fn lemma_each_alone(rows: Tuples, n: nat)
    requires
        n <= rows.len(),
    ensures
        each_row(n, |i: int| Ok::<Tuples, Stop>(seq![rows[i]])) == Ok::<Tuples, Stop>(
            rows.take(n as int),
        ),
    decreases n,
{
    if n == 0 {
        assert(rows.take(0) =~= Seq::empty());
    } else {
        lemma_each_alone(rows, (n - 1) as nat);
        assert(rows.take(n - 1) + seq![rows[n - 1]] =~= rows.take(n as int));
    }
}

/// Whether a plan is the node that the stage asks for, over rows that the stages before it
/// allow.
spec fn is_node_of(q: Asked, t: Tabled, x: Expand, w: World, p: means_as::Plan, at: Scope) -> bool {
    p matches means_as::Plan::Expand { input, columns, index, missing, empty, maps } && gives_so(
        q,
        t,
        w,
        *input,
        at.part(0),
    ) && columns == opening(x).columns && index == index_of(x) && missing == means_as::Choice::Set(
        DropKeep::Keep,
    ) && empty == means_as::Choice::Set(DropKeep::Drop) && maps == means_as::Choice::Set(
        Maps::Entries,
    )
}

/// The same with the limit of the stage.
spec fn is_opened(q: Asked, t: Tabled, x: Expand, w: World, p: means_as::Plan, at: Scope) -> bool {
    match limit_of(x) {
        None => is_node_of(q, t, x, w, p, at),
        Some(n) => p matches means_as::Plan::Filter { input, condition } && is_node_of(
            q,
            t,
            x,
            w,
            *input,
            at.part(0),
        ) && index_of(x) is Some && exists|of: Predicate| #[trigger]
            says(of.formal(), condition) && asks_before(of, index_of(x)->0, n as i64),
    }
}

/// The node alone gives the rows that `spread` says, or a stop of the rows before it.
proof fn lemma_node_of(
    q: Asked,
    t: Tabled,
    x: Expand,
    w: World,
    p: means_as::Plan,
    at: Scope,
) -> (rows: Tuples)
    requires
        covers_expand(q, t, x),
        is_node_of(q, t, x, w, p, at),
    ensures
        match table(w, p, at) {
            Err(stop) => (held_table(q, t, x).may)(Err(stop)),
            Ok(made) => made == spread(rows, told(x)) && (t.may)(Ok(bare_rows(rows))) && all_fit(
                q,
                t,
                bare_rows(rows),
            ),
        },
{
    let input = p->Expand_input;
    match table(w, *input, at.part(0)) {
        Err(stop) => {
            node::lemma_expand_stops(w, p, at, stop);
            let f = Err::<Seq<Record>, Stop>(stop);
            assert((t.may)(f));
            assert(then(t.may, held_rows(q, t, x))(f));
            Seq::empty()
        },
        Ok(rows) => {
            node::lemma_expand_tells(w, p, at, rows);
            rows
        },
    }
}

/// The node gives the rows that `spread` says, or a stop of the rows before it.
proof fn lemma_opened(
    q: Asked,
    t: Tabled,
    x: Expand,
    w: World,
    p: means_as::Plan,
    at: Scope,
) -> (rows: Tuples)
    requires
        covers_expand(q, t, x),
        is_opened(q, t, x, w, p, at),
    ensures
        match table(w, p, at) {
            Err(stop) => (held_table(q, t, x).may)(Err(stop)),
            Ok(made) => made == spread(rows, opening(x)) && (t.may)(Ok(bare_rows(rows))) && all_fit(
                q,
                t,
                bare_rows(rows),
            ),
        },
{
    match limit_of(x) {
        None => {
            assert(told(x) == opening(x));
            lemma_node_of(q, t, x, w, p, at)
        },
        Some(n) => {
            let (input, condition) = (p->Filter_input, p->Filter_condition);
            let rows = lemma_node_of(q, t, x, w, *input, at.part(0));
            let of = choose|of: Predicate| #[trigger]
                says(of.formal(), condition) && asks_before(of, index_of(x)->0, n as i64);
            match table(w, *input, at.part(0)) {
                Err(stop) => {
                    opentide_semantics::equation::filter_is(w, p, at);
                },
                Ok(made) => {
                    lemma_limit_tells(w, p, at, of, told(x), rows, index_of(x)->0, n as i64);
                    assert(limited(told(x), n) == opening(x));
                },
            }
            rows
        },
    }
}

/// Where no element is asked as a type, the node gives the rows that the stage allows.
#[verifier::spinoff_prover]
proof fn lemma_spread_here(q: Asked, t: Tabled, x: Expand, w: World, p: means_as::Plan, at: Scope)
    requires
        covers_expand(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        is_opened(q, t, x, w, p, at),
        casts_in(x, x.lists@.len()) == 0,
    ensures
        gives_so(q, held_table(q, t, x), w, p, at),
{
    let rows = lemma_opened(q, t, x, w, p, at);
    if let Ok(made) = table(w, p, at) {
        let fates = |i: int| Seq::<Fate<Value>>::empty();
        let f = |i: int| Ok::<Tuples, Stop>(seq![made[i]]);
        let g = |i: int| bared(f(i));
        assert forall|i: int| 0 <= i < made.len() implies #[trigger] g(i) == cast_row(
            x,
            made[i].row,
            fates(i),
        ) && casts_here(q, t, x, made[i].row, fates(i)) by {
            super::cast::lemma_as_many_names(x, x.lists@.len());
            assert(bare_rows(seq![made[i]]) =~= seq![made[i].row]);
            assert(with_names(cast_names(x, x.lists@.len()), Seq::empty()) =~= Seq::empty());
            assert forall|k: int| 0 <= k < x.lists@.len() implies !is_cast(
                #[trigger] x.lists@[k],
            ) by {
                if is_cast(x.lists@[k]) {
                    lemma_name_at(x, k as nat, x.lists@.len());
                }
            }
        }
        lemma_made_rows(q, t, x, rows, fates, g);
        let good = |row: Record| fits_row(q, held_table(q, t, x), row);
        lemma_good(q, held_table(q, t, x), made.len(), g, good);
        lemma_bare_each(made.len(), f, g, good);
        lemma_each_alone(made, made.len());
        assert(made.take(made.len() as int) =~= made);
        assert(each_row(made.len(), f) == Ok::<Tuples, Stop>(made));
        assert(each_row(made.len(), g) == Ok::<Seq<Record>, Stop>(bare_rows(made)));
        let all = each_row(made.len(), g)->Ok_0;
        assert forall|j: int| 0 <= j < all.len() implies good(#[trigger] all[j]) by {}
        lemma_good_fit(q, held_table(q, t, x), all, good);
    }
}

/// Rows that have their texts are good ones.
pub(in crate::kql) proof fn lemma_good(
    q: Asked,
    u: Tabled,
    n: nat,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    good: spec_fn(Record) -> bool,
)
    requires
        good == (|row: Record| fits_row(q, u, row)),
        forall|i: int| 0 <= i < n ==> (#[trigger] g(i) matches Ok(more) ==> all_fit(q, u, more)),
    ensures
        forall|i: int|
            0 <= i < n ==> ((#[trigger] g(i)) matches Ok(rows) ==> forall|j: int|
                0 <= j < rows.len() ==> good(#[trigger] rows[j])),
{
    assert forall|i: int| 0 <= i < n implies ((#[trigger] g(i)) matches Ok(rows) ==> forall|j: int|
        0 <= j < rows.len() ==> good(#[trigger] rows[j])) by {
        if let Ok(rows) = g(i) {
            assert(all_fit(q, u, rows));
            assert forall|j: int| 0 <= j < rows.len() implies good(#[trigger] rows[j]) by {
                assert(fits_row(q, u, rows[j]));
            }
        }
    }
}

/// And good ones have them.
pub(in crate::kql) proof fn lemma_good_fit(
    q: Asked,
    u: Tabled,
    rows: Seq<Record>,
    good: spec_fn(Record) -> bool,
)
    requires
        good == (|row: Record| fits_row(q, u, row)),
        forall|j: int| 0 <= j < rows.len() ==> good(#[trigger] rows[j]),
    ensures
        all_fit(q, u, rows),
{
    assert forall|j: int| 0 <= j < rows.len() implies fits_row(q, u, #[trigger] rows[j]) by {
        assert(good(rows[j]));
    }
}

/// Whether the terms of a `map` are those of the elements that are asked as a type.
pub(in crate::kql) open spec fn sets_casts(
    set: Seq<(Text, means_as::Term)>,
    then: Seq<(String, Term)>,
    x: Expand,
    rows: RowsSay,
) -> bool {
    &&& are_casts(then, x, rows, x.lists@.len())
    &&& set.len() == then.len()
    &&& forall|m: int|
        0 <= m < set.len() ==> (#[trigger] set[m]).0 == then[m].0@ && says_term(
            then[m].1.formal(),
            set[m].1,
        )
}

/// What the terms give at a row that has the elements is what the types ask.
pub(in crate::kql) proof fn lemma_casts_here(
    q: Asked,
    t: Tabled,
    x: Expand,
    w: World,
    set: Seq<(Text, means_as::Term)>,
    then: Seq<(String, Term)>,
    row: Record,
    here: Scope,
)
    requires
        sets_casts(set, then, x, q.rows),
        sees(q, w),
        bare(here),
        here.row == row,
    ensures
        casts_here(q, t, x, row, set_fates(w, set, here)),
{
    let fates = set_fates(w, set, here);
    let n = x.lists@.len();
    assert forall|k: int, el: Value|
        #![trigger x.lists@[k], typed_somewhere(q, t, asked_as(x.lists@[k].1), el)]
        0 <= k < n && is_cast(x.lists@[k]) && column(Value::Map(row), name_of(x.lists@[k].0))
            == el implies typed_somewhere(q, t, asked_as(x.lists@[k].1), el)(
        fates[casts_in(x, k as nat) as int],
    ) by {
        let m = casts_in(x, k as nat) as int;
        let to = asked_as(x.lists@[k].1);
        let one_row = on_row(q, t, row);
        lemma_name_at(x, k as nat, n);
        super::cast::lemma_as_many_names(x, n);
        assert(is_cast_of(then[m], x.lists@[k], q.rows));
        assert(asks(one_row, w, here));
        let may = typed_element(one_row, to, el);
        assert(worth_any(w, then[m].1, here, may));
        assert(set[m].0 == then[m].0@);
        assert(comes(w, set[m].1, here, may));
        reveal(outcomes::comes);
        assert(alike(here.part(m as nat), here));
        assert(may(fates[m]));
    }
}

/// The names that the terms are set in are those of their lists.
proof fn lemma_cast_names_are(
    set: Seq<(Text, means_as::Term)>,
    then: Seq<(String, Term)>,
    x: Expand,
    rows: RowsSay,
    k: nat,
)
    requires
        sets_casts(set, then, x, rows),
        k <= x.lists@.len(),
    ensures
        cast_names(x, k).len() == casts_in(x, k),
        forall|m: int| 0 <= m < casts_in(x, k) ==> #[trigger] cast_names(x, k)[m] == set[m].0,
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_cast_names_are(set, then, x, rows, m);
        if is_cast(x.lists@[m as int]) {
            lemma_name_at(x, m, x.lists@.len());
            super::cast::lemma_as_many_names(x, x.lists@.len());
            assert(is_cast_of(then[casts_in(x, m) as int], x.lists@[m as int], rows));
            assert(set[casts_in(x, m) as int].0 == then[casts_in(x, m) as int].0@);
        }
    }
}

/// Where some are, a `map` over the node does.
proof fn lemma_cast_here(
    q: Asked,
    t: Tabled,
    x: Expand,
    then: Seq<(String, Term)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_expand(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        sees(q, w),
        stood(held_table(q, t, x), at),
        p matches means_as::Plan::Map { input, set, keep, drop } && is_opened(
            q,
            t,
            x,
            w,
            *input,
            at.part(0),
        ) && keep is None && drop.names.len() == 0 && drop.like.len() == 0 && sets_casts(
            set,
            then,
            x,
            q.rows,
        ),
    ensures
        gives_so(q, held_table(q, t, x), w, p, at),
{
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let rows = lemma_opened(q, t, x, w, *input, at.part(0));
        if let Ok(made) = table(w, *input, at.part(0)) {
            let n = x.lists@.len();
            let fates = |i: int| set_fates(w, set, at.part(9).on(i as nat, made[i].row));
            let f = |i: int|
                mapped(w, set, keep, drop, made[i], at.part(9).on(i as nat, made[i].row));
            let g = |i: int| bared(f(i));
            lemma_cast_names_are(set, then, x, q.rows, n);
            assert forall|i: int| 0 <= i < made.len() implies #[trigger] g(i) == cast_row(
                x,
                made[i].row,
                fates(i),
            ) && casts_here(q, t, x, made[i].row, fates(i)) by {
                let here = at.part(9).on(i as nat, made[i].row);
                lemma_casts_here(q, t, x, w, set, then, made[i].row, here);
                lemma_stays(made[i].row, keep, drop);
                if let Ok(values) = outcomes::in_order(fates(i)) {
                    lemma_values(fates(i));
                    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= with_names(
                        cast_names(x, n),
                        values,
                    ));
                    assert(g(i)->Ok_0 =~= seq![set_on(made[i].row, set, keep, drop, values)]);
                }
            }
            lemma_made_rows(q, t, x, rows, fates, g);
            let good = |row: Record| fits_row(q, held_table(q, t, x), row);
            lemma_good(q, held_table(q, t, x), made.len(), g, good);
            lemma_bare_each(made.len(), f, g, good);
            if let Ok(all) = each_row(made.len(), g) {
                lemma_good_fit(q, held_table(q, t, x), all, good);
            }
        }
    }
}

/// The node and the test over it are read as what the stage asks for.
proof fn lemma_read_all(
    q: Asked,
    t: Tabled,
    to: formal::Json,
    from: formal::Json,
    pairs: Seq<(String, String)>,
    x: Expand,
    named: Seq<(Text, formal::Json)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        says_plan(to, p),
        are_pairs(pairs, x),
        spreads_all(from, to, pairs, x),
        gives(from, named, q, t),
        runs(q, w, named),
        stood(t, at),
    ensures
        is_opened(q, t, x, w, p, at),
{
    reveal(gives);
    match limit_of(x) {
        None => {
            lemma_read(to, from, pairs, x, p);
            if let means_as::Plan::Expand { input, .. } = p {
                assert(gives_so(q, t, w, *input, at.part(0)));
            }
        },
        Some(n) => {
            let (all, of) = choose|all: formal::Json, of: Predicate| #[trigger]
                is_node(all, "expand"@, members(from, pairs, index_of(x))) && #[trigger] is_filter(
                    to,
                    all,
                    of,
                ) && index_of(x) is Some && asks_before(of, index_of(x)->0, n as i64);
            if let means_as::Plan::Filter { input: under, condition } = p {
                assert(says(of.formal(), condition));
                lemma_read(all, from, pairs, x, *under);
                if let means_as::Plan::Expand { input, .. } = *under {
                    assert(gives_so(q, t, w, *input, at.part(0).part(0)));
                }
            }
        },
    }
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_planned(
    q: Asked,
    t: Tabled,
    x: Expand,
    named: Seq<(Text, formal::Json)>,
    j: formal::Json,
    r: formal::Json,
)
    requires
        covers_expand(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        !hides(x),
        is_planned(j, r, x, q.rows),
        gives(j, named, q, t),
    ensures
        gives(r, named, q, held_table(q, t, x)),
{
    reveal(gives);
    let (pairs, then) = choose|pairs: Seq<(String, String)>, then: Seq<(String, Term)>| #[trigger]
        are_pairs(pairs, x) && #[trigger] are_casts(then, x, q.rows, x.lists@.len()) && spreads(
            j,
            r,
            pairs,
            then,
            x,
        );
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(
            held_table(q, t, x),
            at,
        ) implies #[trigger] gives_so(q, held_table(q, t, x), w, p, at) by {
        if then.len() == 0 {
            lemma_read_all(q, t, r, j, pairs, x, named, w, p, at);
            lemma_spread_here(q, t, x, w, p, at);
        } else {
            let mid = choose|mid: formal::Json| #[trigger]
                spreads_all(j, mid, pairs, x) && is_node(
                    r,
                    "map"@,
                    seq![("input"@, mid), ("set"@, each_pair(then))],
                );
            lemma_map_read(r, mid, then, p);
            if let means_as::Plan::Map { input: under, set, .. } = p {
                lemma_read_all(q, t, mid, j, pairs, x, named, w, *under, at.part(0));
                lemma_cast_here(q, t, x, then, w, p, at);
            }
        }
    }
}

/// The same where the number is taken away again.
pub(in crate::kql) proof fn lemma_spread_plan(
    q: Asked,
    t: Tabled,
    x: Expand,
    named: Seq<(Text, formal::Json)>,
    j: formal::Json,
    r: formal::Json,
)
    requires
        covers_expand(q, t, x),
        t.stored == Map::<Text, Text>::empty(),
        is_spread_plan(j, r, x, q.rows),
        gives(j, named, q, t),
    ensures
        gives(r, named, q, held_table(q, t, x)),
{
    if !hides(x) {
        lemma_planned(q, t, x, named, j, r);
    } else {
        let (all, h) = choose|all: formal::Json, h: String| #[trigger]
            is_planned(j, all, with_number(x, h), q.rows) && h@ == hidden() && is_node(
                r,
                "map"@,
                seq![("input"@, all), ("set"@, each_pair(Seq::empty())), ("drop"@, each(seq![h]))],
            );
        let y = with_number(x, h);
        lemma_with_number(q, t, x, h);
        lemma_planned(q, t, y, named, j, all);
        lemma_apart(t, x);
        lemma_apart(t, y);
        lemma_hidden_plain();
        lemma_none_listed(t, x, hidden(), x.lists@.len());
        assert(well_listed(t, x)) by {
            assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(
                t,
                (#[trigger] x.lists@[k]).0,
            ) is Some by {}
        }
        let gone = seq![h].map_values(|n: String| n@);
        assert(gone =~= seq![hidden()]);
        reveal(gives);
        assert forall|w: World, p: means_as::Plan, at: Scope|
            says_plan(r, p) && runs(q, w, named) && stood(
                held_table(q, t, x),
                at,
            ) implies #[trigger] gives_so(q, held_table(q, t, x), w, p, at) by {
            lemma_drops(r, all, seq![h], p);
            lemma_drop_here(w, p, at, gone);
            let under = *p->Map_input;
            assert(gives_so(q, held_table(q, t, y), w, under, at.part(0)));
            lemma_dropped(q, t, x, y, hidden(), fate_of(table(w, under, at.part(0))));
        }
    }
}

/// Such outcomes are what a row expands to.
pub(in crate::kql) proof fn lemma_expands(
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
        placed(t, expand_of(s)->0, s.is is Expand) == expand_of(s)->0,
        list_values(q, t, s, row, vs),
        expansion(q, t, expand_of(s)->0, row, vs, cs, g),
    ensures
        expands(q, t, s, row, g),
{
    reveal_with_fuel(list_values, 2);
}

/// The columns that the lists are come to what the row holds.
proof fn lemma_lists_come(q: Asked, t: Tabled, s: Stage, x: Expand, row: Record)
    requires
        s.is matches Does::Expand(of) && of == x,
        are_lists(t.columns, x),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        list_values(q, t, s, row, values_held(x, row)),
{
    let vs = values_held(x, row);
    assert forall|k: int| 0 <= k < x.lists@.len() implies match x.lists@[k].0.gives {
        Gives::Named(_, Some(e)) => meaning::value(on_row(q, t, row), e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => meaning::value(on_row(q, t, row), e)(#[trigger] vs[k]),
        _ => false,
    } by {
        assert(is_list(t.columns, x.lists@[k]));
        match x.lists@[k].0.gives {
            Gives::Named(_, Some(e)) => lemma_held_comes(q, t, row, e),
            Gives::Unnamed(e) => lemma_held_comes(q, t, row, e),
            _ => {},
        }
    }
}

/// What the stage makes of a table that is covered.
pub(in crate::kql) proof fn lemma_is(q: Asked, t: Tabled, s: Stage, x: Expand)
    requires
        s.is matches Does::Expand(of) && of == x,
        placed(t, x, true) == x,
        are_lists(t.columns, x),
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

/// That is what the meaning allows.
pub(in crate::kql) proof fn lemma_held_meant(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    named: Seq<(Text, formal::Json)>,
    r: formal::Json,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        placed(t, x, true) == x,
        are_lists(t.columns, x),
        t.stored == Map::<Text, Text>::empty(),
        gives(r, named, q, held_table(q, t, x)),
    ensures
        gives(r, named, q, expanded(q, t, s)),
{
    reveal(gives);
    let (u, v) = (held_table(q, t, x), expanded(q, t, s));
    lemma_is(q, t, s, x);
    assert forall|f: Fate<Seq<Record>>| #[trigger] (u.may)(f) implies (v.may)(f) by {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            (t.may)(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => held_rows(q, t, x)(rows)(f),
            };
        if let Ok(rows) = g {
            let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                picks(rows.len(), held_at(q, t, x, rows), pick, f);
            assert forall|i: int| 0 <= i < rows.len() implies expand_at(q, t, s, rows)(
                i,
                #[trigger] pick(i),
            ) by {
                assert(held_at(q, t, x, rows)(i, pick(i)));
                let vs = values_held(x, rows[i]);
                let cs = choose|cs: Seq<Seq<Fate<Value>>>| #[trigger]
                    expansion(q, t, x, rows[i], vs, cs, pick(i));
                lemma_lists_come(q, t, s, x, rows[i]);
                lemma_expands(q, t, s, rows[i], vs, cs, pick(i));
            }
            assert(picks(rows.len(), expand_at(q, t, s, rows), pick, f));
            assert(expand_rows(q, t, s)(rows)(f));
        }
        assert(then(t.may, expand_rows(q, t, s))(f));
    }
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(v, at) implies #[trigger] gives_so(
        q,
        v,
        w,
        p,
        at,
    ) by {
        assert(gives_so(q, u, w, p, at));
        if let Ok(rows) = table(w, p, at) {
            lemma_fit_alike(q, u, v, bare_rows(rows));
        }
    }
}

/// The stage with the number is covered where the one without is.
proof fn lemma_with_number(q: Asked, t: Tabled, x: Expand, h: String)
    requires
        hides(x),
        h@ == hidden(),
        covers_expand(q, t, x),
    ensures
        covers_expand(q, t, with_number(x, h)),
{
    let y = with_number(x, h);
    lemma_hidden_plain();
    lemma_same_lists(t.columns, x, y, x.lists@.len());
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies no_list_of_one(y, #[trigger] rows[i]) by {
        assert(no_list_of_one(x, rows[i]));
        lemma_same_held(x, y, rows[i]);
    }
    assert(texts_there(q, t, y)) by {
        assert forall|k: int, row: Record, el: Value|
            #![trigger y.lists@[k], typed_element(on_row(q, t, row), Type::Str, el)]
            0 <= k < y.lists@.len() && y.lists@[k].1 == Some(Type::Str) implies always_there(
            typed_element(on_row(q, t, row), Type::Str, el),
        ) by {
            assert(x.lists@[k] == y.lists@[k]);
        }
    }
}

/// The name that is there, if one is.
pub(in crate::kql) open spec fn text_of(name: Option<&String>) -> Option<Text> {
    match name {
        Some(name) => Some(name@),
        None => None,
    }
}

/// What says the lists says nothing else of the stage.
pub(in crate::kql) proof fn lemma_lists_alone(
    x: Expand,
    y: Expand,
    pairs: Seq<(String, String)>,
    then: Seq<(String, Term)>,
    rows: RowsSay,
)
    requires
        x.lists == y.lists,
        are_pairs(pairs, x),
        are_casts(then, x, rows, x.lists@.len()),
    ensures
        are_pairs(pairs, y),
        are_casts(then, y, rows, y.lists@.len()),
{
    super::cast::lemma_casts_in_alone(x, y, x.lists@.len());
    assert forall|k: int|
        0 <= k < y.lists@.len() && super::cast::is_cast(
            #[trigger] y.lists@[k],
        ) implies super::cast::is_cast_of(
        then[casts_in(y, k as nat) as int],
        y.lists@[k],
        rows,
    ) by {
        assert(x.lists@[k] == y.lists@[k]);
        super::cast::lemma_casts_in_alone(x, y, k as nat);
    }
}

/// The lists are the same.
pub(in crate::kql) proof fn lemma_same_lists(
    columns: Seq<(Text, Type)>,
    x: Expand,
    y: Expand,
    n: nat,
)
    requires
        x.lists == y.lists,
    ensures
        some_lists(columns, x, n) == some_lists(columns, y, n),
{
}

/// And so is what a row has of them.
proof fn lemma_same_held(x: Expand, y: Expand, row: Record)
    requires
        x.lists == y.lists,
    ensures
        no_list_of_one(x, row) == no_list_of_one(y, row),
{
    assert(forall|k: int|
        #![trigger held(x, row, k)]
        #![trigger held(y, row, k)]
        held(x, row, k) == held(y, row, k));
}

/// What the lowering of `mv-expand` makes is such a plan of the table it had.
pub(in crate::kql) proof fn lemma_spread(k: Kql, from: Table, to: Table, x: Expand, s: Stage)
    requires
        s.is matches Does::Expand(of) && of == x,
        forall|t: Tabled| t.columns == known(from.columns@) ==> #[trigger] placed(t, x, true) == x,
        are_plain_lists(known(from.columns@), x),
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_spread(
            from,
            to,
            x,
            k.s.follows().says().rows,
        ),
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
        assert(placed(t, x, true) == x);
        let u = expanded(q, t, s);
        if super::computed::covers_computed(q, t, x) {
            super::computed_plan::lemma_not_columns(t.columns, x);
        }
        lemma_is(q, t, s, x);
        lemma_columns(t, x, x.lists@.len());
        assert(after_stage(q, t, s) == u);
        assert(at_work(k, to, q, u));
        if stands(k, from, q, t) {
            lemma_spread_plan(q, t, x, k.s.named(), from.plan.formal(), to.plan.formal());
            lemma_held_meant(q, t, s, x, k.s.named(), to.plan.formal());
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
