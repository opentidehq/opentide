//! The four nodes of `array:append()` on an array held as fields are a flow behind its
//! meaning, where each term is worth what its node needs.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_less, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, ELEMENTS, column_of, list_column, unsaid_value};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::append_does;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::nth;
#[cfg(verus_keep_ghost)]
use super::super::columns::{can_set, lemma_columns_apart};
#[cfg(verus_keep_ghost)]
use super::super::layouts::{columns_of, of_the_event, sets, sets_in};
#[cfg(verus_keep_ghost)]
use super::super::maps::{is_behind, last_of, lemma_given, says_map, then_holds};
#[cfg(verus_keep_ghost)]
use super::super::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::super::{
    May, Shape, asked, behind, changes, each_by, event_of, fit, flows, sits, sound,
};
#[cfg(verus_keep_ghost)]
use super::appended_nodes::{keeps_visible, lemma_first_from, lemma_map_step, stepped};
#[cfg(verus_keep_ghost)]
use super::appended_stage::{
    count_says, first_col, held_says, lemma_append_row, lemma_rows_flow, new_values, of_asked,
    one_for_one, place_says, places, same_new, written_col,
};

verus! {

/// A row that the first node reads is sound.
pub open spec fn read_row(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    row: Record,
) -> bool {
    sound(g, query, cols, row)
}

/// A row behind the first node.
pub open spec fn counted_row(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    row: Record,
) -> bool {
    &&& sound(g, query, cols, row)
    &&& value_at(row, first_col()) is Int
    &&& 0 <= value_at(row, first_col())->Int_0 <= 17
}

/// A row behind the second: the values held are a list of strings, but where the array has
/// more elements than are read.
pub open spec fn held_row(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    row: Record,
) -> bool {
    &&& counted_row(g, query, cols, row)
    &&& forall|i: int|
        0 <= i < listed(value_at(row, written_col())).len() ==> !(#[trigger] listed(
            value_at(row, written_col()),
        )[i] is List)
    &&& value_at(row, first_col()) != Value::Int(17) ==> value_at(row, written_col()) is List
        && listed(value_at(row, written_col())).len() <= i64::MAX && forall|i: int|
        0 <= i < listed(value_at(row, written_col())).len() ==> !(#[trigger] listed(
            value_at(row, written_col()),
        )[i] is Missing)
}

/// The term of the first node counts.
pub open spec fn counts(
    names: Names,
    query: Text,
    cols: super::super::super::meaning::Layout,
    array: Text,
    of: Seq<(String, Term)>,
) -> bool {
    of.len() == 1 && of[0].0@ == first_col() && forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] read_row(ground(w), query, cols, here.row)
            ==> #[trigger] worth(
            w,
            of[0].1,
            here,
            count_says(asked(ground(w), query, cols, here.row), array),
        )
}

/// What the term of the second node is worth of a row.
pub open spec fn held_of(q: Asked, args: Seq<Arg>, depth: nat, at: ByteSpan) -> Value {
    held_says(q, new_values(q, args, depth), unsaid_value(q, "array:append"@, at))
}

/// The term of the second node holds the values.
pub open spec fn holds_new(
    names: Names,
    query: Text,
    cols: super::super::super::meaning::Layout,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    of: Seq<(String, Term)>,
) -> bool {
    of.len() == 1 && of[0].0@ == written_col() && forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] counted_row(ground(w), query, cols, here.row)
            ==> #[trigger] worth(
            w,
            of[0].1,
            here,
            held_of(asked(ground(w), query, cols, here.row), args, depth, at),
        )
}

/// The terms of the third node set the places.
pub open spec fn sets_places(
    names: Names,
    query: Text,
    cols: super::super::super::meaning::Layout,
    array: Text,
    reach: nat,
    of: Seq<(String, Term)>,
) -> bool {
    &&& of.len() == reach
    &&& forall|k: int| 0 <= k < reach ==> (#[trigger] of[k]).0@ == column_of(nth(array, k as nat))
    &&& forall|w: World, here: Scope, k: int|
        has_plans(w, names) && held_row(ground(w), query, cols, here.row) && 0 <= k < reach
            ==> #[trigger] worth(
            w,
            of[k].1,
            here,
            place_says(asked(ground(w), query, cols, here.row), array, k as nat),
        )
}

/// What a call of `array:append()` must have for the four nodes to be its stage.
pub(in crate::cql) open spec fn appendable(
    names: Names,
    s: Shape,
    t: Shape,
    keys: Seq<Text>,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
) -> bool {
    &&& s.cols.around.len() == 0
    &&& !s.cols.lists.contains(list_column(array))
    &&& ELEMENTS + args.len() <= reach <= i64::MAX
    &&& forall|k: nat| k < reach ==> can_set(s.cols, #[trigger] nth(array, k))
    &&& same_new(s.query, s.cols, args, depth)
    &&& t.cols == sets_in(s.cols, places(array, reach))
    &&& t.query == s.query
    &&& t.by == s.by
    &&& heeds(s.by, keys)
    &&& forall|c: Text| #[trigger]
        keys.contains(c) ==> own(c) && c != first_col() && c != written_col()
    &&& forall|g: Ground, row: Record| #[trigger] (t.also)(g, row)
    &&& forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::vendors(g)
    &&& forall|g: Ground, row: Record, i: int|
        sound(g, s.query, s.cols, row) && super::super::vendors(g) && 0 <= i < new_values(
            asked(g, s.query, s.cols, row),
            args,
            depth,
        ).len() ==> one_string(
            #[trigger] new_values(asked(g, s.query, s.cols, row), args, depth)[i],
        )
}

/// A `map` of one column sets that column alone.
proof fn lemma_one_set(row: Record, new: Record, of: Seq<(String, Term)>, to: Text, v: Value)
    requires
        of.len() == 1,
        of[0].0@ == to,
        is_behind(row, new, of, seq![v], None, Seq::empty()),
    ensures
        forall|c: Text| #[trigger]
            value_at(new, c) == if c == to {
                v
            } else {
                value_at(row, c)
            },
{
    let set = of.map_values(|one: (String, Term)| one.0@);
    assert(set =~= seq![to]);
    assert forall|c: Text| #[trigger]
        value_at(new, c) == if c == to {
            v
        } else {
            value_at(row, c)
        } by {
        assert(value_at(new, c) == then_holds(row, set, seq![v], None, Seq::empty(), c));
        reveal_with_fuel(last_of, 3);
        assert(set.drop_last() =~= Seq::empty());
    }
}

/// The `map` of the places sets them and no column of the module's own.
proof fn lemma_places_set(
    row: Record,
    new: Record,
    of: Seq<(String, Term)>,
    array: Text,
    reach: nat,
    values: Seq<Value>,
)
    requires
        of.len() == reach == values.len(),
        forall|k: int| 0 <= k < reach ==> (#[trigger] of[k]).0@ == column_of(nth(array, k as nat)),
        is_behind(row, new, of, values, None, Seq::empty()),
    ensures
        sets(row, new, places(array, reach), values),
        forall|c: Text| own(c) ==> #[trigger] value_at(new, c) == value_at(row, c),
{
    let set = of.map_values(|one: (String, Term)| one.0@);
    assert(set =~= columns_of(places(array, reach)));
    assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c) == {
        let i = last_of(columns_of(places(array, reach)), c);
        if i >= 0 {
            values[i]
        } else {
            value_at(row, c)
        }
    } by {
        assert(value_at(new, c) == then_holds(row, set, values, None, Seq::empty(), c));
    }
    assert forall|c: Text| own(c) implies #[trigger] value_at(new, c) == value_at(row, c) by {
        lemma_given(set, values, c);
        assert(value_at(new, c) == then_holds(row, set, values, None, Seq::empty(), c));
        if last_of(set, c) >= 0 {
            super::super::layouts::lemma_last(set, c);
            lemma_columns_apart(
                nth(array, last_of(set, c) as nat),
                nth(array, last_of(set, c) as nat),
            );
        }
    }
}

/// What the four nodes make of a row.
#[verifier::opaque]
pub open spec fn of_nodes(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
    a: Record,
    r1: Record,
    r2: Record,
    r3: Record,
    b: Record,
) -> bool {
    &&& super::super::vendors(g)
    &&& is_behind(a, r1, of1, seq![count_says(asked(g, query, cols, a), array)], None, Seq::empty())
    &&& visible(r1) == visible(a)
    &&& is_behind(
        r1,
        r2,
        of2,
        seq![held_of(asked(g, query, cols, r1), args, depth, at)],
        None,
        Seq::empty(),
    )
    &&& is_behind(
        r2,
        r3,
        of3,
        Seq::new(reach, |k: int| place_says(asked(g, query, cols, r2), array, k as nat)),
        None,
        Seq::empty(),
    )
    &&& is_behind(r3, b, Seq::empty(), Seq::empty(), None, seq![written_col(), first_col()])
}

// ---- The tables behind the nodes
/// The values of the columns of the first node.
pub open spec fn v1(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    array: Text,
    row: Record,
) -> Seq<Value> {
    seq![count_says(asked(g, query, cols, row), array)]
}

/// Those of the second.
pub open spec fn v2(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    row: Record,
) -> Seq<Value> {
    seq![held_of(asked(g, query, cols, row), args, depth, at)]
}

/// Those of the third.
pub open spec fn v3(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    array: Text,
    reach: nat,
    row: Record,
) -> Seq<Value> {
    Seq::new(reach, |k: int| place_says(asked(g, query, cols, row), array, k as nat))
}

/// The rows of the flow before the nodes.
pub open spec fn was0(g: Ground, names: Names, s: Shape, may: May, rows: Table) -> bool {
    sits(g, s, may, rows) && (names.given)(g)
}

/// Those behind the first node.
pub open spec fn was1(
    g: Ground,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    of1: Seq<(String, Term)>,
    rows: Table,
) -> bool {
    exists|before: Table| #[trigger]
        was0(g, names, s, may, before) && stepped(
            before,
            rows,
            of1,
            |row: Record| v1(g, s.query, s.cols, array, row),
            Seq::empty(),
        )
}

/// Those behind the second.
pub open spec fn was2(
    g: Ground,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    rows: Table,
) -> bool {
    exists|before: Table| #[trigger]
        was1(g, names, s, may, array, of1, before) && stepped(
            before,
            rows,
            of2,
            |row: Record| v2(g, s.query, s.cols, args, depth, at, row),
            Seq::empty(),
        )
}

/// The first node.
proof fn lemma_first_node(
    j0: formal::Json,
    j1: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    of1: Seq<(String, Term)>,
)
    requires
        flows(j0, names, s, may),
        counts(names, s.query, s.cols, array, of1),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::vendors(g),
        forall|p: means::Plan| #[trigger]
            says_plan(j1, p) ==> says_map(p, j0, of1, None, Seq::empty()),
    ensures
        table_of(j1, names, |g: Ground, rows: Table| was1(g, names, s, may, array, of1, rows)),
{
    let query = s.query;
    let cols = s.cols;
    let none = Seq::<Text>::empty();
    let first = |g: Ground, rows: Table| was0(g, names, s, may, rows);
    assert(table_of(j0, names, first)) by {
        reveal(table_of);
    }
    let values = |g: Ground, row: Record| v1(g, query, cols, array, row);
    let good = |g: Ground, row: Record| read_row(g, query, cols, row) && super::super::vendors(g);
    assert forall|w: World, here: Scope, k: int|
        #![trigger worth(w, of1[k].1, here, values(ground(w), here.row)[k])]
        has_plans(w, names) && good(ground(w), here.row) && 0 <= k < of1.len() implies worth(
        w,
        of1[k].1,
        here,
        values(ground(w), here.row)[k],
    ) by {
        assert(k == 0);
    }
    assert forall|g: Ground, rows: Table, i: int| #[trigger]
        first(g, rows) && 0 <= i < rows.len() implies good(g, (#[trigger] rows[i]).row) by {
        assert(fit(g, s, rows[i].row));
    }
    lemma_map_step(j1, j0, names, of1, none, first, values, good);
    let made = |g: Ground, rows: Table|
        exists|before: Table| #[trigger]
            first(g, before) && stepped(before, rows, of1, |row: Record| values(g, row), none);
    let last = |g: Ground, rows: Table| was1(g, names, s, may, array, of1, rows);
    assert forall|g: Ground, rows: Table| #[trigger] made(g, rows) implies last(g, rows) by {
        let before = choose|before: Table| #[trigger]
            first(g, before) && stepped(before, rows, of1, |row: Record| values(g, row), none);
        assert((|row: Record| values(g, row)) =~= (|row: Record| v1(g, query, cols, array, row)));
        assert(was0(g, names, s, may, before));
    }
    lemma_table_less(j1, names, made, last);
}

/// The second node.
proof fn lemma_second_node(
    j1: formal::Json,
    j2: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
)
    requires
        table_of(j1, names, |g: Ground, rows: Table| was1(g, names, s, may, array, of1, rows)),
        of1.len() == 1 && of1[0].0@ == first_col(),
        holds_new(names, s.query, s.cols, args, depth, at, of2),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::vendors(g),
        forall|p: means::Plan| #[trigger]
            says_plan(j2, p) ==> says_map(p, j1, of2, None, Seq::empty()),
    ensures
        table_of(
            j2,
            names,
            |g: Ground, rows: Table| was2(g, names, s, may, array, args, depth, at, of1, of2, rows),
        ),
{
    let query = s.query;
    let cols = s.cols;
    let none = Seq::<Text>::empty();
    let first = |g: Ground, rows: Table| was1(g, names, s, may, array, of1, rows);
    let values = |g: Ground, row: Record| v2(g, query, cols, args, depth, at, row);
    let good = |g: Ground, row: Record|
        counted_row(g, query, cols, row) && super::super::vendors(g);
    assert forall|g: Ground, rows: Table, i: int| #[trigger]
        first(g, rows) && 0 <= i < rows.len() implies good(g, (#[trigger] rows[i]).row) by {
        let before = choose|before: Table| #[trigger]
            was0(g, names, s, may, before) && stepped(
                before,
                rows,
                of1,
                |row: Record| v1(g, query, cols, array, row),
                none,
            );
        let a = before[i].row;
        let r = rows[i].row;
        assert(fit(g, s, a));
        lemma_counted_again(g, query, cols, a, r, of1, array);
    }
    assert forall|w: World, here: Scope, k: int|
        #![trigger worth(w, of2[k].1, here, values(ground(w), here.row)[k])]
        has_plans(w, names) && good(ground(w), here.row) && 0 <= k < of2.len() implies worth(
        w,
        of2[k].1,
        here,
        values(ground(w), here.row)[k],
    ) by {
        assert(k == 0);
    }
    lemma_map_step(j2, j1, names, of2, none, first, values, good);
    let made = |g: Ground, rows: Table|
        exists|before: Table| #[trigger]
            first(g, before) && stepped(before, rows, of2, |row: Record| values(g, row), none);
    let last = |g: Ground, rows: Table|
        was2(g, names, s, may, array, args, depth, at, of1, of2, rows);
    assert forall|g: Ground, rows: Table| #[trigger] made(g, rows) implies last(g, rows) by {
        let before = choose|before: Table| #[trigger]
            first(g, before) && stepped(before, rows, of2, |row: Record| values(g, row), none);
        assert((|row: Record| values(g, row)) =~= (|row: Record|
            v2(g, query, cols, args, depth, at, row)));
        assert(was1(g, names, s, may, array, of1, before));
    }
    lemma_table_less(j2, names, made, last);
}

/// What the four nodes make of some row of the flow.
pub open spec fn nodes_rel(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
    a: Record,
    b: Record,
) -> bool {
    exists|r1: Record, r2: Record, r3: Record| #[trigger]
        of_nodes(g, query, cols, array, args, depth, at, reach, of1, of2, of3, a, r1, r2, r3, b)
}

/// The rows behind the third node.
pub open spec fn was3(
    g: Ground,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
    rows: Table,
) -> bool {
    exists|before: Table| #[trigger]
        was2(g, names, s, may, array, args, depth, at, of1, of2, before) && stepped(
            before,
            rows,
            of3,
            |row: Record| v3(g, s.query, s.cols, array, reach, row),
            Seq::empty(),
        )
}

/// Those behind the fourth.
pub open spec fn was4(
    g: Ground,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
    rows: Table,
) -> bool {
    exists|before: Table| #[trigger]
        was3(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, before) && stepped(
            before,
            rows,
            Seq::<(String, Term)>::empty(),
            |row: Record| Seq::<Value>::empty(),
            seq![written_col(), first_col()],
        )
}

/// The third node.
#[verifier::spinoff_prover]
proof fn lemma_third_node(
    j2: formal::Json,
    j3: formal::Json,
    t: Shape,
    keys: Seq<Text>,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
)
    requires
        table_of(
            j2,
            names,
            |g: Ground, rows: Table| was2(g, names, s, may, array, args, depth, at, of1, of2, rows),
        ),
        appendable(names, s, t, keys, array, args, depth, at, reach),
        of1.len() == 1 && of1[0].0@ == first_col(),
        of2.len() == 1 && of2[0].0@ == written_col(),
        sets_places(names, s.query, s.cols, array, reach, of3),
        forall|p: means::Plan| #[trigger]
            says_plan(j3, p) ==> says_map(p, j2, of3, None, Seq::empty()),
    ensures
        table_of(
            j3,
            names,
            |g: Ground, rows: Table|
                was3(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows),
        ),
{
    let query = s.query;
    let cols = s.cols;
    let none = Seq::<Text>::empty();
    let first = |g: Ground, rows: Table|
        was2(g, names, s, may, array, args, depth, at, of1, of2, rows);
    let values = |g: Ground, row: Record| v3(g, query, cols, array, reach, row);
    let good = |g: Ground, row: Record| held_row(g, query, cols, row) && super::super::vendors(g);
    assert forall|g: Ground, rows: Table, i: int| #[trigger]
        first(g, rows) && 0 <= i < rows.len() implies good(g, (#[trigger] rows[i]).row) by {
        lemma_read_third(
            g,
            names,
            s,
            t,
            keys,
            may,
            array,
            args,
            depth,
            at,
            reach,
            of1,
            of2,
            rows,
            i,
        );
    }
    assert forall|w: World, here: Scope, k: int|
        #![trigger worth(w, of3[k].1, here, values(ground(w), here.row)[k])]
        has_plans(w, names) && good(ground(w), here.row) && 0 <= k < of3.len() implies worth(
        w,
        of3[k].1,
        here,
        values(ground(w), here.row)[k],
    ) by {
        assert(held_row(ground(w), query, cols, here.row));
    }
    lemma_map_step(j3, j2, names, of3, none, first, values, good);
    let made = |g: Ground, rows: Table|
        exists|before: Table| #[trigger]
            first(g, before) && stepped(before, rows, of3, |row: Record| values(g, row), none);
    let last = |g: Ground, rows: Table|
        was3(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows);
    assert forall|g: Ground, rows: Table| #[trigger] made(g, rows) implies last(g, rows) by {
        let before = choose|before: Table| #[trigger]
            first(g, before) && stepped(before, rows, of3, |row: Record| values(g, row), none);
        assert((|row: Record| values(g, row)) =~= (|row: Record|
            v3(g, query, cols, array, reach, row)));
        assert(was2(g, names, s, may, array, args, depth, at, of1, of2, before));
    }
    lemma_table_less(j3, names, made, last);
}

/// A row that the third node reads.
proof fn lemma_read_third(
    g: Ground,
    names: Names,
    s: Shape,
    t: Shape,
    keys: Seq<Text>,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    rows: Table,
    i: int,
)
    requires
        was2(g, names, s, may, array, args, depth, at, of1, of2, rows),
        0 <= i < rows.len(),
        appendable(names, s, t, keys, array, args, depth, at, reach),
        of1.len() == 1 && of1[0].0@ == first_col(),
        of2.len() == 1 && of2[0].0@ == written_col(),
    ensures
        held_row(g, s.query, s.cols, rows[i].row),
        super::super::vendors(g),
{
    let query = s.query;
    let cols = s.cols;
    let none = Seq::<Text>::empty();
    let before = choose|before: Table| #[trigger]
        was1(g, names, s, may, array, of1, before) && stepped(
            before,
            rows,
            of2,
            |row: Record| v2(g, query, cols, args, depth, at, row),
            none,
        );
    let b0 = choose|b0: Table| #[trigger]
        was0(g, names, s, may, b0) && stepped(
            b0,
            before,
            of1,
            |row: Record| v1(g, query, cols, array, row),
            none,
        );
    let a = before[i].row;
    let r = rows[i].row;
    assert(fit(g, s, b0[i].row));
    assert(super::super::vendors(g));
    lemma_counted_again(g, query, cols, b0[i].row, a, of1, array);
    lemma_one_set(a, r, of2, written_col(), held_of(asked(g, query, cols, a), args, depth, at));
    lemma_held(g, names, s, t, keys, array, args, depth, at, reach, a, r);
}

/// The fourth node.
proof fn lemma_fourth_node(
    j3: formal::Json,
    j4: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
)
    requires
        table_of(
            j3,
            names,
            |g: Ground, rows: Table|
                was3(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows),
        ),
        forall|p: means::Plan| #[trigger]
            says_plan(j4, p) ==> says_map(
                p,
                j3,
                Seq::empty(),
                None,
                seq![written_col(), first_col()],
            ),
    ensures
        table_of(
            j4,
            names,
            |g: Ground, rows: Table|
                was4(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows),
        ),
{
    let gone = seq![written_col(), first_col()];
    let of4 = Seq::<(String, Term)>::empty();
    let third = |g: Ground, rows: Table|
        was3(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows);
    let values = |g: Ground, row: Record| Seq::<Value>::empty();
    let any = |g: Ground, row: Record| true;
    lemma_map_step(j4, j3, names, of4, gone, third, values, any);
    let made = |g: Ground, rows: Table|
        exists|before: Table| #[trigger]
            third(g, before) && stepped(before, rows, of4, |row: Record| values(g, row), gone);
    let last = |g: Ground, rows: Table|
        was4(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows);
    assert forall|g: Ground, rows: Table| #[trigger] made(g, rows) implies last(g, rows) by {
        let before = choose|before: Table| #[trigger]
            third(g, before) && stepped(before, rows, of4, |row: Record| values(g, row), gone);
        assert((|row: Record| values(g, row)) =~= (|row: Record| Seq::<Value>::empty()));
        assert(was3(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, before));
    }
    lemma_table_less(j4, names, made, last);
}

/// The rows of all four side by side.
#[verifier::spinoff_prover]
proof fn lemma_side_by_side(
    g: Ground,
    names: Names,
    s: Shape,
    may: May,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
    rows: Table,
)
    requires
        was4(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::vendors(g),
        of1.len() == 1 && of1[0].0@ == first_col(),
    ensures
        exists|before: Table| #[trigger]
            sits(g, s, may, before) && one_for_one(
                g,
                before,
                rows,
                |g: Ground, a: Record, b: Record|
                    nodes_rel(
                        g,
                        s.query,
                        s.cols,
                        array,
                        args,
                        depth,
                        at,
                        reach,
                        of1,
                        of2,
                        of3,
                        a,
                        b,
                    ),
            ),
{
    let query = s.query;
    let cols = s.cols;
    let none = Seq::<Text>::empty();
    let gone = seq![written_col(), first_col()];
    let of4 = Seq::<(String, Term)>::empty();
    let values1 = |row: Record| v1(g, query, cols, array, row);
    let values2 = |row: Record| v2(g, query, cols, args, depth, at, row);
    let values3 = |row: Record| v3(g, query, cols, array, reach, row);
    let values4 = |row: Record| Seq::<Value>::empty();
    let b3 = choose|before: Table| #[trigger]
        was3(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, before) && stepped(
            before,
            rows,
            of4,
            values4,
            gone,
        );
    assert(stepped(b3, rows, of4, values4, gone));
    let b2 = choose|before: Table| #[trigger]
        was2(g, names, s, may, array, args, depth, at, of1, of2, before) && stepped(
            before,
            b3,
            of3,
            values3,
            none,
        );
    assert(stepped(b2, b3, of3, values3, none));
    let b1 = choose|before: Table| #[trigger]
        was1(g, names, s, may, array, of1, before) && stepped(before, b2, of2, values2, none);
    assert(stepped(b1, b2, of2, values2, none));
    let b0 = choose|before: Table| #[trigger]
        was0(g, names, s, may, before) && stepped(before, b1, of1, values1, none);
    assert(stepped(b0, b1, of1, values1, none));
    assert(super::super::vendors(g));
    let r1 = |a: Record, b: Record|
        is_behind(a, b, of1, values1(a), None, none) && visible(b) == visible(a);
    let r2 = |a: Record, b: Record| is_behind(a, b, of2, values2(a), None, none);
    let r3 = |a: Record, b: Record| is_behind(a, b, of3, values3(a), None, none);
    let r4 = |a: Record, b: Record| is_behind(a, b, of4, values4(a), None, gone);
    let rel = |g: Ground, a: Record, b: Record|
        nodes_rel(g, query, cols, array, args, depth, at, reach, of1, of2, of3, a, b);
    assert(keeps_visible(of1, none)) by {
        reveal_strlit("$first");
        assert(own(first_col()));
    }
    lemma_stepped_each(b0, b1, of1, values1, none, r1);
    lemma_stepped_each(b1, b2, of2, values2, none, r2);
    lemma_stepped_each(b2, b3, of3, values3, none, r3);
    lemma_stepped_each(b3, rows, of4, values4, gone, r4);
    let both = |a: Record, b: Record| rel(g, a, b);
    assert forall|a: Record, x: Record, y: Record, z: Record, b: Record|
        #![trigger r1(a, x), r2(x, y), r3(y, z), r4(z, b)]
        r1(a, x) && r2(x, y) && r3(y, z) && r4(z, b) implies both(a, b) by {
        reveal(of_nodes);
        assert(of_nodes(
            g,
            query,
            cols,
            array,
            args,
            depth,
            at,
            reach,
            of1,
            of2,
            of3,
            a,
            x,
            y,
            z,
            b,
        ));
    }
    lemma_chained(b0, b1, b2, b3, rows, r1, r2, r3, r4, both);
    assert(one_for_one(g, b0, rows, rel)) by {
        assert forall|i: int| 0 <= i < rows.len() implies rel(
            g,
            b0[i].row,
            (#[trigger] rows[i]).row,
        ) by {
            assert(both(b0[i].row, rows[i].row));
        }
    }
    assert(sits(g, s, may, b0));
}

/// Each row behind a node is what the node makes of the one before.
proof fn lemma_stepped_each(
    before: Table,
    rows: Table,
    of: Seq<(String, Term)>,
    values: spec_fn(Record) -> Seq<Value>,
    drop: Seq<Text>,
    rel: spec_fn(Record, Record) -> bool,
)
    requires
        stepped(before, rows, of, values, drop),
        forall|a: Record, b: Record|
            #![trigger rel(a, b)]
            is_behind(a, b, of, values(a), None, drop) && (keeps_visible(of, drop) ==> visible(b)
                == visible(a)) ==> rel(a, b),
    ensures
        rows.len() == before.len(),
        forall|i: int| 0 <= i < rows.len() ==> rel(before[i].row, (#[trigger] rows[i]).row),
{
    assert forall|i: int| 0 <= i < rows.len() implies rel(
        before[i].row,
        (#[trigger] rows[i]).row,
    ) by {}
}

/// Four nodes one behind the other.
proof fn lemma_chained(
    b0: Table,
    b1: Table,
    b2: Table,
    b3: Table,
    b4: Table,
    r1: spec_fn(Record, Record) -> bool,
    r2: spec_fn(Record, Record) -> bool,
    r3: spec_fn(Record, Record) -> bool,
    r4: spec_fn(Record, Record) -> bool,
    rel: spec_fn(Record, Record) -> bool,
)
    requires
        b1.len() == b0.len() && b2.len() == b1.len() && b3.len() == b2.len() && b4.len()
            == b3.len(),
        forall|i: int| 0 <= i < b1.len() ==> r1(b0[i].row, (#[trigger] b1[i]).row),
        forall|i: int| 0 <= i < b2.len() ==> r2(b1[i].row, (#[trigger] b2[i]).row),
        forall|i: int| 0 <= i < b3.len() ==> r3(b2[i].row, (#[trigger] b3[i]).row),
        forall|i: int| 0 <= i < b4.len() ==> r4(b3[i].row, (#[trigger] b4[i]).row),
        forall|a: Record, x: Record, y: Record, z: Record, b: Record|
            #![trigger r1(a, x), r2(x, y), r3(y, z), r4(z, b)]
            r1(a, x) && r2(x, y) && r3(y, z) && r4(z, b) ==> rel(a, b),
    ensures
        forall|i: int| 0 <= i < b4.len() ==> rel(b0[i].row, (#[trigger] b4[i]).row),
{
    assert forall|i: int| 0 <= i < b4.len() implies rel(b0[i].row, (#[trigger] b4[i]).row) by {
        assert(r1(b0[i].row, b1[i].row));
        assert(r2(b1[i].row, b2[i].row));
        assert(r3(b2[i].row, b3[i].row));
        assert(r4(b3[i].row, b4[i].row));
    }
}

/// The row behind the first node has the count.
proof fn lemma_counted_again(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    a: Record,
    r: Record,
    of1: Seq<(String, Term)>,
    array: Text,
)
    requires
        sound(g, query, cols, a),
        of1.len() == 1 && of1[0].0@ == first_col(),
        is_behind(a, r, of1, v1(g, query, cols, array, a), None, Seq::empty()),
    ensures
        counted_row(g, query, cols, r),
{
    lemma_one_set(a, r, of1, first_col(), count_says(asked(g, query, cols, a), array));
    lemma_first_from(of_asked(asked(g, query, cols, a)), array, 0);
    lemma_counted(g, query, cols, a, r);
}

/// The flow behind the four nodes is that of the stage.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_append_flow(
    j0: formal::Json,
    j1: formal::Json,
    j2: formal::Json,
    j3: formal::Json,
    j4: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    keys: Seq<Text>,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
)
    requires
        flows(j0, names, s, may),
        appendable(names, s, t, keys, array, args, depth, at, reach),
        counts(names, s.query, s.cols, array, of1),
        holds_new(names, s.query, s.cols, args, depth, at, of2),
        sets_places(names, s.query, s.cols, array, reach, of3),
        forall|p: means::Plan| #[trigger]
            says_plan(j1, p) ==> says_map(p, j0, of1, None, Seq::empty()),
        forall|p: means::Plan| #[trigger]
            says_plan(j2, p) ==> says_map(p, j1, of2, None, Seq::empty()),
        forall|p: means::Plan| #[trigger]
            says_plan(j3, p) ==> says_map(p, j2, of3, None, Seq::empty()),
        forall|p: means::Plan| #[trigger]
            says_plan(j4, p) ==> says_map(
                p,
                j3,
                Seq::empty(),
                None,
                seq![written_col(), first_col()],
            ),
    ensures
        flows(
            j4,
            names,
            t,
            behind(may, each_by(append_does(s.query, s.cols, depth, array, args, at))),
        ),
{
    let query = s.query;
    let cols = s.cols;
    lemma_first_node(j0, j1, names, s, may, array, of1);
    lemma_second_node(j1, j2, names, s, may, array, args, depth, at, of1, of2);
    lemma_third_node(j2, j3, t, keys, names, s, may, array, args, depth, at, reach, of1, of2, of3);
    lemma_fourth_node(j3, j4, names, s, may, array, args, depth, at, reach, of1, of2, of3);
    let rel = |g: Ground, a: Record, b: Record|
        nodes_rel(g, query, cols, array, args, depth, at, reach, of1, of2, of3, a, b);
    let does = append_does(query, cols, depth, array, args, at);
    assert forall|g: Ground, a: Record, b: Record|
        #![trigger rel(g, a, b)]
        fit(g, s, a) && rel(g, a, b) implies {
        &&& fit(g, t, b)
        &&& changes(g, does, event_of(g, s.query, s.cols, a), event_of(g, t.query, t.cols, b))
        &&& forall|c: Text| #[trigger] keys.contains(c) ==> value_at(b, c) == value_at(a, c)
    } by {
        let (r1, r2, r3) = choose|r1: Record, r2: Record, r3: Record| #[trigger]
            of_nodes(
                g,
                query,
                cols,
                array,
                args,
                depth,
                at,
                reach,
                of1,
                of2,
                of3,
                a,
                r1,
                r2,
                r3,
                b,
            );
        lemma_append_one(
            g,
            names,
            s,
            t,
            keys,
            array,
            args,
            depth,
            at,
            reach,
            of1,
            of2,
            of3,
            a,
            r1,
            r2,
            r3,
            b,
        );
    }
    let made = |g: Ground, rows: Table|
        was4(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows);
    let last = |g: Ground, rows: Table|
        exists|before: Table| #[trigger]
            sits(g, s, may, before) && one_for_one(g, before, rows, rel);
    assert forall|g: Ground, rows: Table| #[trigger] made(g, rows) implies last(g, rows) by {
        lemma_side_by_side(g, names, s, may, array, args, depth, at, reach, of1, of2, of3, rows);
    }
    lemma_table_less(j4, names, made, last);
    lemma_rows_flow(j4, names, s, t, may, does, rel, keys);
}

/// A row that has the count is sound and has it.
proof fn lemma_counted(
    g: Ground,
    query: Text,
    cols: super::super::super::meaning::Layout,
    a: Record,
    r: Record,
)
    requires
        sound(g, query, cols, a),
        forall|c: Text| #[trigger]
            value_at(r, c) == if c == first_col() {
                value_at(r, first_col())
            } else {
                value_at(a, c)
            },
        value_at(r, first_col()) is Int,
        0 <= value_at(r, first_col())->Int_0 <= 17,
    ensures
        counted_row(g, query, cols, r),
{
    super::appended_stage::lemma_own_column(g, query, cols, a, r, first_col());
}

/// A row that has the values is one of those that the third node reads.
proof fn lemma_held(
    g: Ground,
    names: Names,
    s: Shape,
    t: Shape,
    keys: Seq<Text>,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    a: Record,
    r: Record,
)
    requires
        appendable(names, s, t, keys, array, args, depth, at, reach),
        super::super::vendors(g),
        counted_row(g, s.query, s.cols, a),
        forall|c: Text| #[trigger]
            value_at(r, c) == if c == written_col() {
                held_of(asked(g, s.query, s.cols, a), args, depth, at)
            } else {
                value_at(a, c)
            },
    ensures
        held_row(g, s.query, s.cols, r),
{
    let q = asked(g, s.query, s.cols, a);
    super::appended_stage::lemma_own_column(g, s.query, s.cols, a, r, written_col());
    reveal_strlit("$first");
    reveal_strlit("$written");
    assert(first_col().len() != written_col().len());
    assert(value_at(r, first_col()) == value_at(a, first_col()));
    let v = held_of(q, args, depth, at);
    assert(value_at(r, written_col()) == v);
    assert(q.env == g.env);
    assert(one_string(unsaid_value(q, "array:append"@, at)));
    if value_at(a, first_col()) != Value::Int(17) {
        let all = args.map_values(|x: Arg| super::super::super::meaning::arg_value(q, x, depth));
        all.lemma_filter_len(|x: Value| super::super::super::stages::there(x));
    }
    assert forall|i: int|
        0 <= i < listed(v).len() && value_at(a, first_col()) != Value::Int(17) implies !(
    #[trigger] listed(v)[i] is Missing) by {
        assert(listed(v) == new_values(q, args, depth));
        let all = args.map_values(|x: Arg| super::super::super::meaning::arg_value(q, x, depth));
        all.lemma_filter_pred(|x: Value| super::super::super::stages::there(x), i);
    }
    assert forall|i: int| 0 <= i < listed(v).len() implies !(#[trigger] listed(v)[i] is List) by {
        if value_at(a, first_col()) != Value::Int(17) {
            assert(listed(v) == new_values(q, args, depth));
            assert(one_string(new_values(q, args, depth)[i]));
        } else {
            assert(v == unsaid_value(q, "array:append"@, at));
            assert(listed(v) =~= seq![v]);
        }
    }
}

/// The fourth node takes the two columns.
proof fn lemma_gone(r: Record, b: Record)
    requires
        is_behind(r, b, Seq::empty(), Seq::empty(), None, seq![written_col(), first_col()]),
    ensures
        forall|c: Text| #[trigger]
            value_at(b, c) == if c == first_col() || c == written_col() {
                Value::Missing
            } else {
                value_at(r, c)
            },
{
    let gone = seq![written_col(), first_col()];
    assert forall|c: Text| #[trigger]
        value_at(b, c) == if c == first_col() || c == written_col() {
            Value::Missing
        } else {
            value_at(r, c)
        } by {
        let set = Seq::<(String, Term)>::empty().map_values(|one: (String, Term)| one.0@);
        assert(set =~= Seq::empty());
        assert(value_at(b, c) == then_holds(r, set, Seq::empty(), None, gone, c));
        reveal_with_fuel(last_of, 2);
        assert(gone[0] == written_col() && gone[1] == first_col());
        assert(gone.contains(c) <==> c == written_col() || c == first_col());
    }
}

/// The four nodes of one row.
#[verifier::spinoff_prover]
proof fn lemma_append_one(
    g: Ground,
    names: Names,
    s: Shape,
    t: Shape,
    keys: Seq<Text>,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
    of1: Seq<(String, Term)>,
    of2: Seq<(String, Term)>,
    of3: Seq<(String, Term)>,
    a: Record,
    r1: Record,
    r2: Record,
    r3: Record,
    b: Record,
)
    requires
        appendable(names, s, t, keys, array, args, depth, at, reach),
        of1.len() == 1 && of1[0].0@ == first_col(),
        of2.len() == 1 && of2[0].0@ == written_col(),
        of3.len() == reach,
        forall|k: int| 0 <= k < reach ==> (#[trigger] of3[k]).0@ == column_of(nth(array, k as nat)),
        fit(g, s, a),
        of_nodes(
            g,
            s.query,
            s.cols,
            array,
            args,
            depth,
            at,
            reach,
            of1,
            of2,
            of3,
            a,
            r1,
            r2,
            r3,
            b,
        ),
    ensures
        fit(g, t, b),
        changes(
            g,
            append_does(s.query, s.cols, depth, array, args, at),
            event_of(g, s.query, s.cols, a),
            event_of(g, t.query, t.cols, b),
        ),
        forall|c: Text| #[trigger] keys.contains(c) ==> value_at(b, c) == value_at(a, c),
{
    reveal(of_nodes);
    let query = s.query;
    let cols = s.cols;
    let none = Seq::<Text>::empty();
    let gone = seq![written_col(), first_col()];
    let q0 = asked(g, query, cols, a);
    let q2 = asked(g, query, cols, r2);
    lemma_one_set(a, r1, of1, first_col(), count_says(q0, array));
    lemma_one_set(r1, r2, of2, written_col(), held_of(asked(g, query, cols, r1), args, depth, at));
    let values = Seq::new(reach, |k: int| place_says(q2, array, k as nat));
    lemma_places_set(r2, r3, of3, array, reach, values);
    lemma_gone(r3, b);
    assert(q0.env == g.env);
    assert(one_string(unsaid_value(q0, "array:append"@, at)));
    assert forall|i: int| 0 <= i < new_values(q0, args, depth).len() implies one_string(
        #[trigger] new_values(q0, args, depth)[i],
    ) by {}
    lemma_append_row(g, query, cols, a, r1, r2, r3, b, array, args, depth, at, reach);
    assert((t.also)(g, b));
    assert forall|c: Text| #[trigger] keys.contains(c) implies value_at(b, c) == value_at(a, c) by {
        assert(own(c) && c != first_col() && c != written_col());
        assert(value_at(r3, c) == value_at(r2, c));
        assert(value_at(r2, c) == value_at(r1, c));
        assert(value_at(r1, c) == value_at(a, c));
    }
}

} // verus!
