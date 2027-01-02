//! The rows of a table that `defineTable()` makes: what the plan under its name gives is a
//! table that the pages say the call makes (`table_rows`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{
    Ground, Names, ground, has_all, has_most, has_plans, lemma_more_names, lemma_named_table,
    lemma_table_of, table_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::joins::{Include, only};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::{Defined, Rows, defined_says, rows_tried, table_rows};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, joins};
#[cfg(verus_keep_ghost)]
use super::joins_meets::lemma_holds_all;
#[cfg(verus_keep_ghost)]
use super::joins_pairs::reads_sub;
#[cfg(verus_keep_ghost)]
use super::layouts::lemma_last;
#[cfg(verus_keep_ghost)]
use super::maps::{last_of, lemma_then_holds, says_map};
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, alike, all_alike, arranged, asked, event_of, events, fit, flows, in_turn,
    sits, sound, worth_there,
};

verus! {

/// A row of a table as an event: its columns by their names, as `match()` and `readFile()`
/// read them.
pub open spec fn row_of(row: Record) -> Event {
    |name: Text|
        if name.len() == 0 {
            Value::Map(row)
        } else {
            value_at(row, name)
        }
}

/// The same of all its rows, in the order they stand in.
pub open spec fn rows_of(made: Table) -> Events {
    made.map_values(|t: Tuple| row_of(t.row))
}

/// Whether what a plan gives are rows that a table may have.
pub open spec fn holds_rows(g: Ground, rows: Rows, made: Table) -> bool {
    exists|said: Events| #[trigger] rows(g, said) && all_alike(said, rows_of(made))
}

/// Whether a plan gives such rows in every run.
pub open spec fn gives_rows(j: formal::Json, names: Names, rows: Rows) -> bool {
    table_of(j, names, |g: Ground, made: Table| holds_rows(g, rows, made))
}

/// What is known of a table that the lowering has: the call that defines it, in which text
/// and how deep, the rows that the pages say it has, and the plan that gives them, with the
/// plans that had a name then.
pub ghost struct Told {
    /// The text that the call is in.
    pub query: Text,
    /// The `defineTable()` call.
    pub call: Call,
    /// How deep that text is among the saved searches.
    pub depth: nat,
    /// The rows that the pages say the table has.
    pub rows: Rows,
    /// The plans that had a name when the table was made.
    pub names: Names,
    /// The plan that gives the rows.
    pub plan: formal::Json,
}

/// Whether that is so, where these plans have a name.
pub open spec fn holds_told(told: Told, of: Names) -> bool {
    &&& has_all(of, told.names)
    &&& defined_says(told.query, told.call, told.depth, told.rows)
    &&& gives_rows(told.plan, told.names, told.rows)
}

/// Whether the plan of a table got this name after the table was made.
pub open spec fn named_since(told: Told, name: Text, of: Names) -> bool {
    exists|k: int|
        told.names.plans.len() <= k < of.plans.len() && #[trigger] of.plans[k] == (name, told.plan)
}

/// It has the name still where more plans get one.
pub(in crate::cql) proof fn lemma_named_still(told: Told, name: Text, of: Names, more: Names)
    requires
        named_since(told, name, of),
        has_all(more, of),
    ensures
        named_since(told, name, more),
{
    let k = choose|k: int|
        told.names.plans.len() <= k < of.plans.len() && #[trigger] of.plans[k] == (name, told.plan);
    assert(more.plans[k] == (name, told.plan));
}

/// Whether nothing is granted of a run, so that what a plan gives in every run says nothing.
pub open spec fn grants_nothing(names: Names) -> bool {
    forall|g: Ground| !(#[trigger] (names.given)(g))
}

/// Whether a plan gives the rows that the pages say of the `defineTable()` that a name stands
/// for, the text of that call read `depth` deep.
pub open spec fn gives_defined(j: formal::Json, names: Names, one: Defined, depth: nat) -> bool {
    exists|rows: Rows|
        {
            &&& #[trigger] rows_tried(rows)
            &&& defined_says(one.query, one.call, depth, rows)
            &&& gives_rows(j, names, rows)
        }
}

/// What a proof shows of the depth it found for the text of a call, so that the choice of it
/// has a trigger.
pub open spec fn depth_tried(depth: nat) -> bool {
    true
}

/// The same for a stage that is read `reader` deep: where `deep` is said, the text of the call
/// was read as much deeper as it is in saved searches.
pub open spec fn gives_as_deep(
    j: formal::Json,
    names: Names,
    one: Defined,
    reader: nat,
    deep: bool,
) -> bool {
    exists|depth: nat|
        {
            &&& #[trigger] depth_tried(depth)
            &&& grants_nothing(names) || gives_defined(j, names, one, depth)
            &&& deep ==> depth == reader + one.within
        }
}

/// The same of that plan at its place.
pub(in crate::cql) proof fn lemma_defined_placed(
    j: formal::Json,
    r: formal::Json,
    names: Names,
    one: Defined,
    depth: nat,
)
    requires
        gives_defined(j, names, one, depth),
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> says_plan(j, p),
    ensures
        gives_defined(r, names, one, depth),
{
    let rows = choose|rows: Rows|
        {
            &&& #[trigger] rows_tried(rows)
            &&& defined_says(one.query, one.call, depth, rows)
            &&& gives_rows(j, names, rows)
        };
    reveal(table_of);
    assert(gives_rows(r, names, rows));
}

/// What a reference to a file says: its name, and the columns that are read of it.
pub open spec fn said_of_file(file: Text, columns: Seq<String>) -> Seq<(Text, formal::Json)> {
    seq![("name"@, formal::Json::Str(file)), ("columns"@, each(columns))]
}

/// Whether a plan is a reference to a file, for these columns of it.
pub open spec fn is_reference(j: formal::Json, file: Text, columns: Seq<String>) -> bool {
    exists|plain: formal::Json|
        {
            &&& #[trigger] is_node(plain, "reference"@, said_of_file(file, columns))
            &&& forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_plan(plain, p)
        }
}

/// A reference to the plan of a table gives the rows of the table.
pub(in crate::cql) proof fn lemma_read_by_name(
    told: Told,
    one: Defined,
    name: Text,
    of: Names,
    r: formal::Json,
)
    requires
        holds_told(told, of),
        named_since(told, name, of),
        refers(r, name),
        told.query == one.query,
        told.call == one.call,
    ensures
        gives_defined(r, of, one, told.depth),
{
    let k = choose|k: int|
        told.names.plans.len() <= k < of.plans.len() && #[trigger] of.plans[k] == (name, told.plan);
    let less = Names { plans: of.plans.take(k), ..of };
    let more = Names { plans: of.plans.take(k + 1), ..of };
    let may = |g: Ground, made: Table| holds_rows(g, told.rows, made);
    assert forall|i: int| 0 <= i < told.names.plans.len() implies #[trigger] told.names.plans[i]
        == less.plans[i] by {
        assert(told.names.plans[i] == of.plans[i]);
    }
    assert(has_most(less, told.names));
    lemma_more_names(told.plan, told.names, less, may);
    assert(more.plans.last() == of.plans[k]);
    assert forall|i: int| 0 <= i < less.plans.len() implies #[trigger] less.plans[i]
        == more.plans[i] by {}
    lemma_named_table(told.plan, r, name, less, more, may);
    assert forall|i: int| 0 <= i < more.plans.len() implies #[trigger] more.plans[i]
        == of.plans[i] by {}
    lemma_more_names(r, more, of, may);
    assert(rows_tried(told.rows));
}

/// A table stays what it is where more plans get a name.
pub(in crate::cql) proof fn lemma_told_still(told: Told, of: Names, more: Names)
    requires
        holds_told(told, of),
        has_all(more, of),
    ensures
        holds_told(told, more),
{
    assert forall|i: int| 0 <= i < told.names.plans.len() implies #[trigger] told.names.plans[i]
        == more.plans[i] by {
        assert(told.names.plans[i] == of.plans[i]);
    }
    assert forall|i: int| 0 <= i < told.names.once.len() implies #[trigger] told.names.once[i]
        == more.once[i] by {
        assert(told.names.once[i] == of.once[i]);
    }
}

/// Whether the terms of a table's columns are the fields of its `include`.
pub open spec fn reads_included(
    names: Names,
    query: Text,
    cols: super::super::meaning::Layout,
    of: Seq<(String, Term)>,
    inc: Seq<Text>,
) -> bool {
    &&& of.len() == inc.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).0@ == inc[i] && worth_there(
            names,
            query,
            cols,
            of[i].1,
            |q: Asked| field(q, inc[i]),
        )
}

/// The row of a table that a row of the subquery gives.
spec fn tabled(g: Ground, s: Shape, inc: Seq<Text>, from: Record, to: Record) -> bool {
    forall|name: Text|
        name.len() > 0 ==> #[trigger] value_at(to, name) == only(
            event_of(g, s.query, s.cols, from),
            Include::Only(inc),
        )(name)
}

/// The columns set on a row, and nothing else kept, are what `include` names of it.
proof fn lemma_tabled(
    g: Ground,
    s: Shape,
    inc: Seq<Text>,
    from: Record,
    set: Seq<(Text, means::Term)>,
    values: Seq<Value>,
    to: Record,
)
    requires
        set.len() == inc.len() == values.len(),
        forall|i: int| 0 <= i < inc.len() ==> (#[trigger] set[i]).0 == inc[i],
        forall|i: int|
            0 <= i < inc.len() ==> #[trigger] values[i] == field(
                asked(g, s.query, s.cols, from),
                inc[i],
            ),
        to == set_on(
            from,
            set,
            Some(means::Naming { names: Seq::empty(), like: Seq::empty() }),
            means::Naming { names: Seq::empty(), like: Seq::empty() },
            values,
        ),
    ensures
        tabled(g, s, inc, from, to),
{
    let none = Seq::<Text>::empty();
    assert forall|name: Text| name.len() > 0 implies #[trigger] value_at(to, name) == only(
        event_of(g, s.query, s.cols, from),
        Include::Only(inc),
    )(name) by {
        lemma_then_holds(from, set, inc, values, Some(none), none, name);
        lemma_last(inc, name);
        let k = last_of(inc, name);
        if k >= 0 {
            assert(values[k] == field(asked(g, s.query, s.cols, from), inc[k]));
        }
    }
}

/// The table that the columns make of the rows of the subquery.
proof fn lemma_columns_made(
    w: World,
    input: formal::Json,
    names: Names,
    s: Shape,
    of: Seq<(String, Term)>,
    inc: Seq<Text>,
    p: means::Plan,
    at: Scope,
    rows: Table,
) -> (made: Table)
    requires
        has_plans(w, names),
        says_map(p, input, of, Some(Seq::<Text>::empty()), Seq::empty()),
        reads_included(names, s.query, s.cols, of, inc),
        table(w, *p->Map_input, at.part(0)) == Ok::<Table, Stop>(rows),
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(made),
        made.len() == rows.len(),
        forall|i: int|
            0 <= i < made.len() ==> tabled(ground(w), s, inc, rows[i].row, #[trigger] made[i].row),
{
    hide(tabled);
    let g = ground(w);
    let (set, stay, go) = (p->Map_set, p->Map_keep, p->Map_drop);
    let values = |r: Record|
        Seq::new(inc.len(), |i: int| field(asked(g, s.query, s.cols, r), inc[i]));
    let good = |r: Record| sound(g, s.query, s.cols, r);
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
        w,
        set[k].1,
        here,
        values(here.row)[k],
    ) by {
        let says = |q: Asked| field(q, inc[k]);
        assert(of[k].0@ == inc[k]);
        assert(worth(w, of[k].1, here, says(asked(g, s.query, s.cols, here.row))));
        assert(says_term(of[k].1.formal(), set[k].1));
    }
    lemma_map_on(w, p, at, values, good);
    let made = rows.map_values(
        |u: Tuple| Tuple { row: set_on(u.row, set, stay, go, values(u.row)), ..u },
    );
    assert forall|i: int| 0 <= i < made.len() implies tabled(
        g,
        s,
        inc,
        rows[i].row,
        #[trigger] made[i].row,
    ) by {
        let u = rows[i].row;
        assert forall|k: int| 0 <= k < inc.len() implies (#[trigger] set[k]).0 == inc[k] by {
            assert(set[k].0 == of[k].0@);
        }
        lemma_tabled(g, s, inc, u, set, values(u), made[i].row);
    }
    made
}

/// Where each of the rows stands in an order.
spec fn place_in(order: Seq<int>, i: int) -> int {
    choose|j: int| 0 <= j < order.len() && order[j] == i
}

/// The places of an order are an order.
proof fn lemma_places_in(order: Seq<int>)
    requires
        is_order(order, order.len()),
    ensures
        ({
            let back = Seq::new(order.len(), |i: int| place_in(order, i));
            &&& is_order(back, order.len())
            &&& forall|i: int| 0 <= i < order.len() ==> order[#[trigger] back[i]] == i
        }),
{
    let n = order.len();
    let back = Seq::new(n, |i: int| place_in(order, i));
    assert(order.no_duplicates());
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] back[i] < n && order[back[i]] == i by {
        lemma_holds_all(order, n, i);
        let j = choose|j: int| 0 <= j < order.len() && order[j] == i;
        assert(order[j] == i);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] back[i]
        != #[trigger] back[j] by {
        assert(order[back[i]] == i && order[back[j]] == j);
    }
}

/// Rows that sit as the result of the subquery make a table that the pages say.
proof fn lemma_held(
    g: Ground,
    s: Shape,
    source: May,
    read: Stage,
    may: May,
    inc: Seq<Text>,
    rows: Table,
    made: Table,
)
    requires
        sits(g, s, may, rows),
        reads_sub(source, read, may),
        made.len() == rows.len(),
        forall|i: int|
            0 <= i < made.len() ==> tabled(g, s, inc, rows[i].row, #[trigger] made[i].row),
    ensures
        holds_rows(g, table_rows(source, read, Include::Only(inc)), made),
{
    let include = Include::Only(inc);
    let order = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    let own = events(g, s, rows);
    let after = arranged(own, order);
    assert(may(g, after));
    let (before, result) = choose|before: Events, result: Events|
        #![trigger read(g, before, result)]
        source(g, before) && read(g, before, result) && all_alike(result, after);
    lemma_places_in(order);
    let back = Seq::new(order.len(), |i: int| place_in(order, i));
    let less = result.map_values(|row: Event| only(row, include));
    let said = back.map_values(|i: int| less[i]);
    let sub = |x: Events, r: Events| read(g, x, r);
    assert(sub(before, result));
    assert(is_order(back, less.len()));
    assert(super::super::stages::in_any_order(less, said));
    assert(joins::table_of(rows_asked(g), before, sub, include, said));
    assert(table_rows(source, read, include)(g, said));
    let to = rows_of(made);
    assert forall|i: int| 0 <= i < said.len() implies alike(
        #[trigger] said[i],
        #[trigger] to[i],
    ) by {
        let j = back[i];
        assert(order[j] == i);
        assert(said[i] == only(result[j], include));
        assert(after[j] == own[i]);
        assert(alike(result[j], after[j]));
        assert(tabled(g, s, inc, rows[i].row, made[i].row));
        assert forall|name: Text| name.len() > 0 implies #[trigger] said[i](name)
            == #[trigger] to[i](name) by {
            assert(result[j](name) == after[j](name));
            assert(to[i](name) == value_at(made[i].row, name));
        }
    }
    assert(all_alike(said, to));
}

/// A column that `include` names twice is one column.
pub(in crate::cql) proof fn lemma_included_once(
    j: formal::Json,
    names: Names,
    source: May,
    read: Stage,
    a: Seq<Text>,
    b: Seq<Text>,
)
    requires
        forall|name: Text| #[trigger] a.contains(name) == b.contains(name),
        gives_rows(j, names, table_rows(source, read, Include::Only(a))),
    ensures
        gives_rows(j, names, table_rows(source, read, Include::Only(b))),
{
    let (first, other) = (Include::Only(a), Include::Only(b));
    let (from, to) = (table_rows(source, read, first), table_rows(source, read, other));
    assert forall|row: Event| #[trigger] only(row, first) == only(row, other) by {
        assert(only(row, first) =~= only(row, other));
    }
    assert forall|g: Ground, said: Events| #[trigger] from(g, said) implies to(g, said) by {
        let sub = |s: Events, r: Events| read(g, s, r);
        let before = choose|before: Events| #[trigger]
            source(g, before) && joins::table_of(rows_asked(g), before, sub, first, said);
        let result = choose|result: Events| #[trigger]
            sub(before, result) && super::super::stages::in_any_order(
                result.map_values(|row: Event| only(row, first)),
                said,
            );
        assert(result.map_values(|row: Event| only(row, first)) =~= result.map_values(
            |row: Event| only(row, other),
        ));
        assert(joins::table_of(rows_asked(g), before, sub, other, said));
    }
    assert forall|g: Ground, made: Table| #[trigger] holds_rows(g, from, made) implies holds_rows(
        g,
        to,
        made,
    ) by {
        let said = choose|said: Events| #[trigger] from(g, said) && all_alike(said, rows_of(made));
        assert(to(g, said));
    }
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(made) && holds_rows(ground(w), to, made)) by {
        let may = |g: Ground, made: Table| holds_rows(g, from, made);
        lemma_table_of(w, j, p, at, names, may);
        let made = table(w, p, at)->Ok_0;
        assert(holds_rows(ground(w), from, made));
    }
}

/// What the plan of a table gives in one run.
proof fn lemma_one_run(
    w: World,
    p: means::Plan,
    at: Scope,
    input: formal::Json,
    names: Names,
    s: Shape,
    source: May,
    read: Stage,
    may: May,
    of: Seq<(String, Term)>,
    inc: Seq<Text>,
)
    requires
        has_plans(w, names),
        flows(input, names, s, may),
        reads_sub(source, read, may),
        reads_included(names, s.query, s.cols, of, inc),
        says_map(p, input, of, Some(Seq::<Text>::empty()), Seq::empty()),
    ensures
        table(w, p, at) matches Ok(made) && holds_rows(
            ground(w),
            table_rows(source, read, Include::Only(inc)),
            made,
        ),
{
    let g = ground(w);
    let from = *p->Map_input;
    lemma_table_of(
        w,
        input,
        from,
        at.part(0),
        names,
        |g: Ground, rows: Table| sits(g, s, may, rows),
    );
    let rows = table(w, from, at.part(0))->Ok_0;
    assert(sits(g, s, may, rows));
    let made = lemma_columns_made(w, input, names, s, of, inc, p, at, rows);
    lemma_held(g, s, source, read, may, inc, rows, made);
}

/// The plan of a table gives rows that the pages say it has.
pub(in crate::cql) proof fn lemma_gives_rows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    source: May,
    read: Stage,
    may: May,
    of: Seq<(String, Term)>,
    inc: Seq<Text>,
)
    requires
        flows(input, names, s, may),
        reads_sub(source, read, may),
        reads_included(names, s.query, s.cols, of, inc),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, Some(Seq::<Text>::empty()), Seq::empty()),
    ensures
        gives_rows(j, names, table_rows(source, read, Include::Only(inc))),
{
    let said = table_rows(source, read, Include::Only(inc));
    let holds = |g: Ground, made: Table| holds_rows(g, said, made);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(made) && holds(ground(w), made)) by {
        assert(says_map(p, input, of, Some(Seq::<Text>::empty()), Seq::empty()));
        lemma_one_run(w, p, at, input, names, s, source, read, may, of, inc);
    }
    assert(table_of(j, names, holds)) by {
        reveal(table_of);
    }
}

} // verus!
