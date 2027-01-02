//! What the expansion of one plain column of lists is made of (#5243): a `map` that sets the
//! list in a column of its own, the expansion of that, and a `map` without it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, place, value_at};
use vstd::prelude::*;

use super::Kql;
use super::MOST_WORK;
use super::applied_list::{lemma_listed_worth, lists_or_null};
use super::applied_project::covers_applied_projected;
use super::applied_project_plan::{lemma_projected_same, lemma_projected_stage};
use super::applied_rows::{lemma_applied_stages, lemma_types, said_of};
use super::applied_term::is_listed_term;
use super::applied_where::{
    adds_only, check_where_beside_covered, check_where_covered, covers_apply, is_added,
    is_plain_where, is_where_beside, lemma_applied_columns, lemma_beside_columns,
    lemma_covered_apply, lemma_given_stays, stays_on,
};
use super::computed::{
    as_list, check_its_column_is_covered, check_its_names, covers_computed, hidden_columns,
    hides_as, holds_none, lemma_as_list, list_value, listed_table, reads_hidden, values_covered,
};
use super::computed_plan::{is_listed, lemma_listed_here};
use super::extended::covers_extend;
use super::extended::lemma_found_set;
use super::frame::{covered as asks, had_room, holds as asks_a_bool};
use super::meaning::tables::at_row;
use super::meaning::tables::expanded::{
    applied, expand_at, expand_of, expand_rows, expanded, expands, expansion, list_values,
};
use super::meaning::tables::expanded::{
    applied_columns, as_named, is_listed as in_lists, names_once, placed, sub_table, well_listed,
};
use super::meaning::tables::expanded::{list_name, listed_columns};
use super::meaning::tables::named::items_of;
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{has_column, set_column};
use super::meaning::tables::shapes::{shape_applied, shape_step};
use super::meaning::values::{bind, element, indexed, mapped, member, property, reading, readings};
use super::meaning::{Asked, Tabled, found, is_test, kept_as, plain, read, value};
use super::meaning::{constant, loose, type_of, written_here};
use super::sorted::order_is_read;
use super::sourced::lemma_map_read;
use super::sourced::names_of_query;
use super::spread::{
    are_lists, covers_expand, held, held_table, is_list, is_spread_plan, lemma_expands,
    lemma_spread_plan, list_of, name_of, names_well, no_list_of_one, none_cast, some_lists,
    texts_there,
};
use super::staged::{
    after_stage, after_stages, all_fit, at_work, bare, bare_rows, carries, covers_stage,
    covers_stages, covers_where, fits_row, gives, gives_so, lemma_beside_on, lemma_past_room,
    may_name, moves_on, runs, sees, stands, stood, walks_first, walks_stage_by, walks_stages,
    works,
};
use super::tree::{Argument, Does, Expand, Expr, Gives, Item, Says, Stage};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::profile::RowsSay;
use crate::told::outcomes::{Comes, comes, just, worth_any};

verus! {

/// Whether a table is another with the column's list expanded, by these nodes.
pub(in crate::kql) open spec fn is_applied_by(
    from: Table,
    to: Table,
    x: Expand,
    y: Expand,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    first: formal::Json,
    second: formal::Json,
    name: Text,
    rows: RowsSay,
) -> bool {
    &&& is_listed(from, to, x, y, set, gone, first, second, rows)
    &&& reads_hidden(x, y)
    &&& set.len() == 1
    &&& set[0].0@ == hides_as(x, 0)
    &&& forall|m: means::Term| #[trigger]
        says_term(set[0].1.formal(), m) ==> is_listed_term(m, name)
}

/// The same by some nodes.
pub(in crate::kql) open spec fn is_applied_column(
    from: Table,
    to: Table,
    x: Expand,
    name: Text,
    rows: RowsSay,
) -> bool {
    exists|
        y: Expand,
        set: Seq<(String, Term)>,
        gone: Seq<String>,
        first: formal::Json,
        second: formal::Json,
    | #[trigger]
        is_applied_by(from, to, x, y, set, gone, first, second, name, rows)
}

/// Whether the proof covers this expansion of a table: one `dynamic` column by its name
/// ([`list_of`]), under that name or a new one ([`name_of`]), whose rows hold what
/// [`lists_or_null`] takes, and nothing is called as the column that the lowering sets it in.
pub(in crate::kql) open spec fn covers_applied_list(q: Asked, t: Tabled, x: Expand) -> bool {
    &&& x.lists@.len() == 1 && (x.lists@[0].0.gives is Unnamed || (
    x.lists@[0].0.gives matches Gives::Named(_, Some(_)))) && x.lists@[0].1 is None
    &&& x.index is None && x.limit is None && !x.copied && !x.as_arrays
    &&& list_of(x.lists@[0].0) matches Some(name) && {
        &&& found(t.columns, name) == Some(Type::Dyn)
        &&& doubled(name) == name
        &&& doubled(name_of(x.lists@[0].0)) == name_of(x.lists@[0].0)
        &&& !has_column(t.columns, as_list(name_of(x.lists@[0].0)))
        &&& forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
                ==> lists_or_null(column(Value::Map(#[trigger] rows[i]), name)) && !holds(
                rows[i],
                as_list(name_of(x.lists@[0].0)),
            )
    }
    &&& t.stored == Map::<Text, Text>::empty()
}

/// The value of the column is one that the list may come to.
proof fn lemma_column_value(q: Asked, t: Tabled, x: Expand, row: Record)
    requires
        covers_applied_list(q, t, x),
    ensures
        super::meaning::value(on_row(q, t, row), list_value(x, 0))(
            Ok::<Value, Stop>(column(Value::Map(row), list_of(x.lists@[0].0)->0)),
        ),
{
    let one_row = on_row(q, t, row);
    let name = list_of(x.lists@[0].0)->0;
    let e = list_value(x, 0);
    let v = column(Value::Map(row), name);
    assert(e.says matches Says::Name(n) && n.text@ == name);
    assert(!is_test(e));
    assert(super::meaning::value(one_row, e) == plain(one_row, e));
    assert(plain(one_row, e) == read(one_row, name, Type::Dyn));
    assert(kept_as(one_row.stored, name) == name);
    assert(just(v)(Ok::<Value, Stop>(v)));
    assert(super::meaning::values::reading(v, false, v));
    assert(super::meaning::values::held_as(v, Type::Dyn)(Ok::<Value, Stop>(v)));
    assert(read(one_row, name, Type::Dyn)(Ok::<Value, Stop>(v)));
}

/// What comes to one value comes to one of some that hold it.
proof fn lemma_comes_through_just(w: World, y: means::Term, at: Scope, v: Value, may: Comes)
    requires
        comes(w, y, at, just(v)),
        may(Ok::<Value, Stop>(v)),
    ensures
        comes(w, y, at, may),
{
    reveal(comes);
}

/// The first `map` gives the table with its list.
pub(in crate::kql) proof fn lemma_applied_first(
    q: Asked,
    t: Tabled,
    x: Expand,
    set: Seq<(String, Term)>,
    named: Seq<(Text, formal::Json)>,
    j: formal::Json,
    r: formal::Json,
)
    requires
        covers_applied_list(q, t, x),
        set.len() == 1,
        set[0].0@ == hides_as(x, 0),
        forall|m: means::Term| #[trigger]
            says_term(set[0].1.formal(), m) ==> is_listed_term(m, list_of(x.lists@[0].0)->0),
        gives(j, named, q, t),
        is_node(r, "map"@, seq![("input"@, j), ("set"@, each_pair(set))]),
    ensures
        gives(r, named, q, listed_table(q, t, x)),
{
    reveal(gives);
    let name = list_of(x.lists@[0].0)->0;
    let made = seq![(set[0].1, Type::Dyn)];
    assert forall|w: World, p: means::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(
            listed_table(q, t, x),
            at,
        ) implies #[trigger] gives_so(q, listed_table(q, t, x), w, p, at) by {
        lemma_map_read(r, j, set, p);
        if let means::Plan::Map { input, set: sets, keep, drop } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            assert(sets.len() == 1);
            assert(set[0].0@ == hides_as(x, 0));
            assert forall|i: int| 0 <= i < sets.len() implies (#[trigger] sets[i]).0 == hides_as(
                x,
                i,
            ) && says_term(made[i].0.formal(), sets[i].1) by {}
            if let Ok(rows) = table(w, *input, at.part(0)) {
                let all = bare_rows(rows);
                assert forall|i: int, n: int|
                    0 <= i < rows.len() && 0 <= n < made.len() implies worth_any(
                    w,
                    (#[trigger] made[n]).0,
                    at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                    super::meaning::value(on_row(q, t, rows[i].row), list_value(x, n)),
                ) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(all[i] == rows[i].row);
                    assert(fits_row(q, t, all[i]));
                    lemma_listed_worth(w, made[n].0, name, here);
                    lemma_column_value(q, t, x, all[i]);
                    let v = column(Value::Map(all[i]), name);
                    let may = super::meaning::value(on_row(q, t, all[i]), list_value(x, n));
                    assert(may(Ok::<Value, Stop>(v)));
                    assert forall|y: means::Term| #[trigger]
                        says_term(made[n].0.formal(), y) implies comes(w, y, here, may) by {
                        lemma_comes_through_just(w, y, here, v, may);
                    }
                }
            }
            lemma_listed_here(q, t, x, made, w, p, at);
        }
    }
}

/// The expansion reads the list from its column, which the table with it is covered for, and
/// gives what the lowering gives of such a `dynamic` column.
pub(in crate::kql) proof fn lemma_applied_second(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    named: Seq<(Text, formal::Json)>,
    first: formal::Json,
    second: formal::Json,
)
    requires
        covers_applied_list(q, t, x),
        reads_hidden(x, y),
        is_spread_plan(first, second, y, q.rows),
        gives(first, named, q, listed_table(q, t, x)),
    ensures
        gives(second, named, q, held_table(q, listed_table(q, t, x), y)),
{
    let u = listed_table(q, t, x);
    let name = name_of(x.lists@[0].0);
    lemma_as_list(name, name);
    reveal_with_fuel(hidden_columns, 2);
    assert(name_of(x.lists@[0].0) == name);
    assert(u.columns == set_column(t.columns, as_list(name), Type::Dyn));
    lemma_found_set(t.columns, as_list(name), Type::Dyn, as_list(name));
    let item = y.lists@[0];
    assert(list_of(item.0) == Some(as_list(name)));
    assert(is_list(u.columns, item));
    assert(some_lists(u.columns, y, 1));
    assert(are_lists(u.columns, y));
    assert(names_well(u, y));
    assert forall|rows: Seq<Record>, i: int|
        (u.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, u, rows) && 0 <= i
            < rows.len() implies no_list_of_one(y, #[trigger] rows[i]) by {}
    assert(texts_there(q, u, y));
    assert(covers_expand(q, u, y));
    lemma_spread_plan(q, u, y, named, first, second);
}

/// A plain example meets it: a table of one `dynamic` column `l`, whose rows hold lists of one
/// bag, as a rule's `modifiedProperties` mostly are, and `mv-apply l on (…)`.
proof fn check_a_plain_list_is_covered(q: Asked, t: Tabled, x: Expand, rows: Seq<Record>)
    requires
        x.lists@.len() == 1 && x.lists@[0].0.gives is Unnamed && x.lists@[0].1 is None,
        x.index is None && x.limit is None && !x.copied && !x.as_arrays,
        list_of(x.lists@[0].0) == Some("l"@),
        t.columns == seq![("l"@, Type::Dyn)],
        t.stored == Map::<Text, Text>::empty(),
        t.may == (|f: Fate<Seq<Record>>| f == Ok::<Seq<Record>, Stop>(rows)),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] rows[i] == seq![
                ("l"@, Value::List(seq![Value::Map(seq![("a"@, Value::Int(1))])])),
            ],
    ensures
        covers_applied_list(q, t, x),
{
    reveal_strlit("l");
    reveal_strlit("list::");
    let name = "l"@;
    assert(doubled(name) == name);
    assert(as_list(name).len() == 7);
    assert(found(t.columns, name) == Some(Type::Dyn)) by {
        reveal_with_fuel(found, 2);
    }
    assert forall|got: Seq<Record>, i: int|
        (t.may)(Ok::<Seq<Record>, Stop>(got)) && all_fit(q, t, got) && 0 <= i
            < got.len() implies lists_or_null(column(Value::Map(#[trigger] got[i]), name))
        && !holds(got[i], as_list(name)) by {
        assert(got == rows);
        let row = rows[i];
        let v = Value::List(seq![Value::Map(seq![("a"@, Value::Int(1))])]);
        assert(row == seq![(name, v)]);
        assert(row.drop_last() =~= Seq::empty());
        assert(place(row, name) == 0);
        assert(place(row, as_list(name)) == -1) by {
            reveal_with_fuel(place, 2);
        }
        assert(holds(row, name) && value_at(row, name) == v);
        assert(column(Value::Map(row), name) == v) by {
            reveal_with_fuel(column, 2);
        }
    }
}

/// So does the same list under a new name, `mv-apply x = l on (…)`.
proof fn check_a_renamed_list_is_covered(q: Asked, t: Tabled, x: Expand, rows: Seq<Record>)
    requires
        x.lists@.len() == 1 && x.lists@[0].1 is None,
        x.lists@[0].0.gives matches Gives::Named(name, Some(_)) && name@ == "x"@,
        x.index is None && x.limit is None && !x.copied && !x.as_arrays,
        list_of(x.lists@[0].0) == Some("l"@),
        t.columns == seq![("l"@, Type::Dyn)],
        t.stored == Map::<Text, Text>::empty(),
        t.may == (|f: Fate<Seq<Record>>| f == Ok::<Seq<Record>, Stop>(rows)),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] rows[i] == seq![
                ("l"@, Value::List(seq![Value::Map(seq![("a"@, Value::Int(1))])])),
            ],
    ensures
        covers_applied_list(q, t, x),
{
    reveal_strlit("l");
    reveal_strlit("x");
    reveal_strlit("list::");
    let name = "l"@;
    assert(doubled(name) == name);
    assert(name_of(x.lists@[0].0) == "x"@);
    assert(doubled("x"@) == "x"@);
    assert(as_list("x"@).len() == 7);
    assert(found(t.columns, name) == Some(Type::Dyn)) by {
        reveal_with_fuel(found, 2);
    }
    assert forall|got: Seq<Record>, i: int|
        (t.may)(Ok::<Seq<Record>, Stop>(got)) && all_fit(q, t, got) && 0 <= i
            < got.len() implies lists_or_null(column(Value::Map(#[trigger] got[i]), name))
        && !holds(got[i], as_list("x"@)) by {
        assert(got == rows);
        let row = rows[i];
        let v = Value::List(seq![Value::Map(seq![("a"@, Value::Int(1))])]);
        assert(row == seq![(name, v)]);
        assert(row.drop_last() =~= Seq::empty());
        assert(place(row, name) == 0);
        assert(place(row, as_list("x"@)) == -1) by {
            reveal_with_fuel(place, 2);
        }
        assert(holds(row, name) && value_at(row, name) == v);
        assert(column(Value::Map(row), name) == v) by {
            reveal_with_fuel(column, 2);
        }
    }
}

/// The loop over the stages may end for want of room, and the order goes after it.
pub(in crate::kql) proof fn lemma_stages_ended(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    last: Table,
    to: Table,
    of: Seq<Stage>,
    n: nat,
)
    requires
        n <= of.len(),
        walks_first(ordered, k, from, after, last, of, n),
        n == of.len() || after.work >= MOST_WORK,
        last.order@.len() == 0 ==> to == last,
    ensures
        walks_stages(ordered, k, from, after, to, of),
{
    if n < of.len() {
        lemma_past_room(ordered, k, from, after, last, of, n);
    }
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger works(k, from, q, t), sees(q, w)]
        works(k, from, q, t) && sees(q, w) && covers_stages(q, t, of, of.len()) && ordered
            == order_is_read(q.names) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stages(q, t, of, of.len()),
    ) by {
        if n < of.len() {
            assert(carries(k, from, after, last, q, t, after_stages(q, t, of, of.len())));
        } else {
            assert(carries(k, from, after, last, q, t, after_stages(q, t, of, of.len())));
        }
    }
}

/// Whether the proof covers a stage of `mv-apply`'s pipeline: a `where` or an `extend`, as a
/// stage of a query is. It is said apart from `covers_stage`, which so asks it of no other.
pub(in crate::kql) open spec fn covers_added(q: Asked, t: Tabled, of: Stage) -> bool {
    match of.is {
        Does::Where(Some(e)) => covers_where(q, t, e),
        Does::Extend(items) => covers_extend(q, t, items@),
        _ => false,
    }
}

/// The same of each stage, of the table that the ones before it make.
pub(in crate::kql) open spec fn covers_adds(q: Asked, t: Tabled, of: Seq<Stage>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> covers_added(q, after_stages(q, t, of, i as nat), #[trigger] of[i])
}

/// Such stages are covered as the stages of a query.
pub(in crate::kql) proof fn lemma_adds_covered(q: Asked, t: Tabled, of: Seq<Stage>)
    requires
        covers_adds(q, t, of),
    ensures
        covers_stages(q, t, of, of.len()),
{
    assert forall|i: int| 0 <= i < of.len() implies covers_stage(
        q,
        after_stages(q, t, of, i as nat),
        #[trigger] of[i],
    ) by {
        assert(covers_added(q, after_stages(q, t, of, i as nat), of[i]));
    }
}

/// Whether a list is a value that stands for all of it, under a name: a member or an element of
/// a `dynamic`, a `split`, or a text column read as JSON. The lowering makes of `mv-apply` of one
/// what `mv-expand` of it does, for a closed table that has nothing called as the column that
/// the list is set in.
pub(in crate::kql) open spec fn is_whole_value(columns: Seq<(Text, Type)>, x: Expand) -> bool {
    &&& x.lists@.len() == 1 && x.lists@[0].1 is None && x.index is None && x.limit is None
    &&& !has_column(columns, hides_as(x, 0))
    &&& x.lists@[0].0.gives matches Gives::Named(_, Some(e)) && match e.says {
        Says::Member(..) | Says::Index(..) => true,
        Says::Call(c) => c.stands is Nothing && (c.name@ == "split"@ || {
            &&& c.name@ == "parse_json"@ || c.name@ == "todynamic"@ || c.name@ == "parsejson"@
            &&& c.args@.len() == 1
            &&& c.args@[0] matches Argument::Of(a) && a.says matches Says::Name(n)
                && n.stands is Nothing && found(columns, n.text@) == Some(Type::Str)
        }),
        _ => false,
    }
}

/// Whether the proof covers an `mv-apply` that is expanded in its column: what the theorem of
/// the meaning asks, what `mv-expand` of the list asks, and that the stages are covered over
/// the rows that it makes.
#[verifier::opaque]
pub(in crate::kql) open spec fn covers_applied_in_place(q: Asked, t: Tabled, s: Stage) -> bool {
    s.is matches Does::Apply(x, stages, _) && {
        &&& covers_apply(q, t, s)
        &&& (covers_expand(q, t, x) && none_cast(x)) || covers_computed(q, t, x)
        &&& covers_adds(q, expanded(q, t, s), stages@)
    }
}

/// What the proof covers of the list of an `mv-apply`: of a column of lists what either expansion
/// of it asks, and of any other list that it is a whole value.
pub(in crate::kql) open spec fn covers_list(q: Asked, t: Tabled, s: Stage) -> bool {
    s.is matches Does::Apply(x, _, _) && if are_lists(t.columns, x) {
        covers_applied_list(q, t, x)
    } else {
        is_whole_value(t.columns, x)
    }
}

/// What the proof covers of an `mv-apply`: one of `where` and `extend`, or one that ends in a
/// `project`, whose list is covered. The lowering chooses by what it knows of the list and its
/// copies, which nothing is asked of.
pub(in crate::kql) open spec fn covers_applied(q: Asked, t: Tabled, s: Stage) -> bool {
    &&& covers_applied_in_place(q, t, s) || covers_applied_projected(q, t, s)
    &&& covers_list(q, t, s)
}

/// A name of something that reads the rows around one.
pub(in crate::kql) open spec fn reads_around_name(name: Text) -> bool {
    name == "prev"@ || name == "next"@ || "row_"@.is_prefix_of(name)
}

/// Any name in the query, a column's too, may be of such a thing.
pub(in crate::kql) open spec fn names_read_around(names: Set<Text>) -> bool {
    exists|n: Text| #[trigger] names.contains(n) && reads_around_name(n)
}

/// Whether a condition holds a `*`, where `reads_all` of `tabular/columns.rs` looks.
pub(in crate::kql) open spec fn holds_star(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Star => true,
        // An arm of its own for each, though two say the same: in a shared arm the list is a
        // choice between the two for the solver, which no trigger can hold.
        Says::All(each) => exists|i: int| 0 <= i < each@.len() && holds_star(#[trigger] each@[i]),
        Says::Any(each) => exists|i: int| 0 <= i < each@.len() && holds_star(#[trigger] each@[i]),
        Says::Compare(_, a, b) => holds_star(*a) || holds_star(*b),
        Says::Not(call) => exists|i: int|
            0 <= i < call.args@.len() && match #[trigger] call.args@[i] {
                Argument::Of(e) => holds_star(e),
                _ => false,
            },
        Says::Call(call) => exists|i: int|
            0 <= i < call.args@.len() && match #[trigger] call.args@[i] {
                Argument::Of(e) => holds_star(e),
                _ => false,
            },
        _ => false,
    }
}

/// A `where` that holds a `*`, or an `extend` with an item that has no one name.
pub(in crate::kql) open spec fn stage_reads_beyond(s: Stage) -> bool {
    match s.is {
        Does::Where(Some(of)) => holds_star(of),
        Does::Extend(items) => exists|i: int|
            0 <= i < items@.len() && !((#[trigger] items@[i]).gives is Named),
        Does::Project(items) => exists|i: int|
            0 <= i < items@.len() && !((#[trigger] items@[i]).gives is Named),
        _ => false,
    }
}

/// Whether something of such an `mv-apply` reads the elements around one or every column.
pub(in crate::kql) open spec fn reads_beyond_row(names: Set<Text>, of: Seq<Stage>) -> bool {
    names_read_around(names) || exists|i: int|
        0 <= i < of.len() && stage_reads_beyond(#[trigger] of[i])
}

/// What the lists of an `mv-apply` make of a table's columns does not depend on its rows.
pub(in crate::kql) proof fn lemma_same_lists(a: Tabled, b: Tabled, x: Expand)
    requires
        a.columns == b.columns,
        a.open == b.open,
        a.stored == b.stored,
        a.given == b.given,
    ensures
        well_listed(a, x) == well_listed(b, x),
        sub_table(a, x, Seq::empty()).columns == sub_table(b, x, Seq::empty()).columns,
        forall|sub: Tabled| #[trigger] applied_columns(a, x, sub) == applied_columns(b, x, sub),
        forall|sub: Tabled| #[trigger]
            applied_columns(a, as_named(a.columns, x, false), sub) == applied_columns(
                b,
                as_named(a.columns, x, false),
                sub,
            ),
{
    assert forall|it: Item| #[trigger] list_name(a, it) == list_name(b, it) by {}
    lemma_same_listed(a, b, x, x.lists@.len());
    let named = as_named(a.columns, x, false);
    lemma_same_listed(a, b, named, named.lists@.len());
    assert(placed(a, x, false) == placed(b, x, false));
    lemma_same_listed(a, b, placed(a, x, false), x.lists@.len());
    if well_listed(a, x) {
        assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(
            b,
            (#[trigger] x.lists@[k]).0,
        ) is Some by {
            assert(list_name(a, x.lists@[k].0) is Some);
        }
    }
    if well_listed(b, x) {
        assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(
            a,
            (#[trigger] x.lists@[k]).0,
        ) is Some by {
            assert(list_name(b, x.lists@[k].0) is Some);
        }
    }
    lemma_applied_alike(a, b, x);
    lemma_applied_alike(a, b, named);
}

/// The columns after an `mv-apply` read of its table the columns alone.
proof fn lemma_applied_alike(a: Tabled, b: Tabled, x: Expand)
    requires
        a.columns == b.columns,
    ensures
        forall|sub: Tabled| #[trigger] applied_columns(a, x, sub) == applied_columns(b, x, sub),
{
    assert forall|sub: Tabled| #[trigger]
        applied_columns(a, x, sub) == applied_columns(b, x, sub) by {
        let one = |c: (Text, Type)| !in_lists(a, x, c.0) || has_column(sub.columns, c.0);
        let other = |c: (Text, Type)| !in_lists(b, x, c.0) || has_column(sub.columns, c.0);
        assert forall|c: (Text, Type)| #[trigger] one(c) == other(c) by {
            assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(
                a,
                (#[trigger] x.lists@[k]).0,
            ) == list_name(b, x.lists@[k].0) by {}
            assert(in_lists(a, x, c.0) == in_lists(b, x, c.0));
        }
        assert(one =~= other);
    }
}

proof fn lemma_same_listed(a: Tabled, b: Tabled, x: Expand, k: nat)
    requires
        a.columns == b.columns,
    ensures
        listed_columns(a, x, k) == listed_columns(b, x, k),
    decreases k,
{
    if 0 < k <= x.lists@.len() {
        lemma_same_listed(a, b, x, (k - 1) as nat);
        assert(list_name(a, x.lists@[k - 1].0) == list_name(b, x.lists@[k - 1].0));
    }
}

/// The shape of an `mv-apply`'s pipeline is that of the walk of its stages.
pub(in crate::kql) proof fn lemma_shape_walked(
    q: Asked,
    start: Tabled,
    s: Stage,
    of: Seq<Stage>,
    n: nat,
)
    requires
        s.is matches Does::Apply(_, stages, _) && of.len() <= stages@.len() && forall|i: int|
            0 <= i < of.len() ==> #[trigger] of[i] == stages@[i],
        adds_only(of),
        n <= of.len(),
    ensures
        shape_applied(q, start, s, n) == said_of(
            after_stages(q, start, of, n),
            shape_applied(q, start, s, n).may,
        ),
    decreases n,
{
    lemma_given_stays(q, start, of, n);
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_shape_walked(q, start, s, of, k);
        lemma_given_stays(q, start, of, k);
        let st = of[n - 1];
        assert(is_added(of[n - 1]));
        if let Does::Extend(_) = st.is {
            lemma_types(
                q,
                after_stages(q, start, of, k),
                shape_applied(q, start, s, k),
                st,
                items_of(st).len(),
            );
        }
        let (b, a) = (after_stages(q, start, of, k), shape_applied(q, start, s, k));
        assert(a == said_of(b, a.may));
        assert(shape_applied(q, start, s, n) == shape_step(q, a, st));
        assert(after_stages(q, start, of, n) == after_stage(q, b, st));
        assert(shape_step(q, a, st).columns == shape_step(q, b, st).columns);
        assert(shape_step(q, a, st).open == shape_step(q, b, st).open);
        assert(shape_step(q, a, st).stored == shape_step(q, b, st).stored);
        assert(shape_step(q, a, st).given == after_stages(q, start, of, n).given);
    }
}

/// The columns of covered stages are the same from two tables of the same columns, whatever
/// else they say of themselves.
pub(in crate::kql) proof fn lemma_shape_alike(
    q: Asked,
    start: Tabled,
    other: Tabled,
    s: Stage,
    of: Seq<Stage>,
    n: nat,
)
    requires
        s.is matches Does::Apply(_, stages, _) && of.len() <= stages@.len() && forall|i: int|
            0 <= i < of.len() ==> #[trigger] of[i] == stages@[i],
        adds_only(of),
        n <= of.len(),
        other.columns == start.columns,
        other.open == start.open,
        other.stored == start.stored,
        other.given == start.given,
    ensures
        ({
            let (a, c) = (shape_applied(q, other, s, n), shape_applied(q, start, s, n));
            a.columns == c.columns && a.open == c.open && a.stored == c.stored && a.given == c.given
        }),
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_shape_alike(q, start, other, s, of, k);
        lemma_shape_walked(q, start, s, of, k);
        lemma_given_stays(q, start, of, k);
        let st = of[n - 1];
        assert(is_added(of[n - 1]));
        let (b, a) = (after_stages(q, start, of, k), shape_applied(q, other, s, k));
        let c = shape_applied(q, start, s, k);
        if let Does::Extend(_) = st.is {
            lemma_types(q, b, a, st, items_of(st).len());
            lemma_types(q, b, c, st, items_of(st).len());
        }
        assert(shape_applied(q, other, s, n) == shape_step(q, a, st));
        assert(shape_applied(q, start, s, n) == shape_step(q, c, st));
    }
}

/// The columns after an `mv-apply` read of its pipeline the columns alone.
pub(in crate::kql) proof fn lemma_columns_alike(t: Tabled, x: Expand, a: Tabled, c: Tabled)
    requires
        a.columns == c.columns,
    ensures
        applied_columns(t, x, a) == applied_columns(t, x, c),
{
    assert(applied_columns(t, x, a) =~= applied_columns(t, x, c));
}

/// What a covered `mv-apply` makes of a table's columns does not depend on its rows.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_apply_same(q: Asked, was: Tabled, before: Tabled, of: Stage)
    requires
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
        covers_applied(q, before, of),
    ensures
        ({
            let (is, made) = (shape_step(q, was, of), after_stage(q, before, of));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    hide(covers_applied);
    hide(after_stage);
    hide(applied);
    hide(applied_columns);
    if covers_applied_projected(q, before, of) {
        lemma_projected_same(q, was, before, of);
        return;
    }
    let made = after_stage(q, before, of);
    lemma_apply_stage(q, before, of);
    lemma_covered_adds(q, before, of);
    if let Does::Apply(x, stages, _) = of.is {
        lemma_same_lists(was, before, x);
        let (start, other) = (sub_table(before, x, Seq::empty()), sub_table(was, x, Seq::empty()));
        lemma_shape_alike(q, start, other, of, stages@, stages@.len());
        lemma_columns_alike(
            before,
            as_named(before.columns, x, false),
            shape_applied(q, other, of, stages@.len()),
            shape_applied(q, start, of, stages@.len()),
        );
        let (now, then) = (shape_step(q, was, of), shape_step(q, before, of));
        assert(now.columns == then.columns);
        assert(now.open == then.open);
        assert(now.stored == then.stored);
        assert(now.given == then.given);
        assert(then.columns == made.columns && then.open == made.open);
    }
}

/// What an `mv-apply` that only adds is as a stage.
#[verifier::spinoff_prover]
proof fn lemma_adding_stage(q: Asked, t: Tabled, of: Stage)
    requires
        of.is matches Does::Apply(x, stages, _) && adds_only(stages@) && well_listed(t, x),
    ensures
        after_stage(q, t, of) == applied(q, t, of),
        shape_step(q, t, of).columns == applied(q, t, of).columns,
        shape_step(q, t, of).open == applied(q, t, of).open,
        shape_step(q, t, of).stored == t.stored,
        shape_step(q, t, of).given == t.given,
        after_stage(q, t, of).stored == t.stored,
        after_stage(q, t, of).given == t.given,
{
    if let Does::Apply(x, stages, _) = of.is {
        let added = stages@;
        let start = sub_table(t, x, Seq::empty());
        assert forall|k: int| 0 <= k < added.len() implies !((#[trigger] added[k]).is is Sort) by {
            assert(is_added(added[k]));
        }
        lemma_applied_stages(q, start, of, added.len());
        lemma_shape_walked(q, start, of, added, added.len());
    }
}

/// Only what such a stage is asked for that of a covered one.
proof fn lemma_covered_adds(q: Asked, t: Tabled, of: Stage)
    requires
        covers_applied(q, t, of),
        !covers_applied_projected(q, t, of),
    ensures
        of.is matches Does::Apply(x, stages, _) && adds_only(stages@) && well_listed(t, x),
{
    reveal(covers_applied_in_place);
}

/// What a covered `mv-apply` is as a stage.
pub(in crate::kql) proof fn lemma_apply_stage(q: Asked, t: Tabled, of: Stage)
    requires
        covers_applied(q, t, of),
    ensures
        after_stage(q, t, of) == applied(q, t, of),
        shape_step(q, t, of).columns == applied(q, t, of).columns,
        shape_step(q, t, of).open == applied(q, t, of).open,
        shape_step(q, t, of).stored == t.stored,
        shape_step(q, t, of).given == t.given,
        after_stage(q, t, of).stored == t.stored,
        after_stage(q, t, of).given == t.given,
{
    hide(covers_applied);
    if covers_applied_projected(q, t, of) {
        lemma_projected_stage(q, t, of);
        return;
    }
    lemma_covered_adds(q, t, of);
    lemma_adding_stage(q, t, of);
}

/// The choice's walk of a covered `mv-apply` is that of the stage.
pub(in crate::kql) proof fn lemma_chosen_stage(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    made: Result<Table, Table>,
    to: Table,
    of: Stage,
)
    requires
        of.is matches Does::Apply(_, stages, _) && super::anew::covered::stays_in_place(stages@),
        walks_chosen(k.ordered, k, from, after, made, of),
        made == Ok::<Table, Table>(to),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries(k, from, after, to, q, t, after_stage(q, t, of)) by {
        lemma_apply_stage(q, t, of);
    }
}

/// Where the choice takes nothing, nothing is covered, and so nothing is claimed.
pub(in crate::kql) proof fn lemma_chosen_none(
    ordered: bool,
    k: Kql,
    from: Table,
    left: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        of.is is Apply,
        walks_chosen(k.ordered, k, from, k, Err(left), of),
        super::anew::covered::walks_anew(k.ordered, k, from, k, Err(left), of),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries(k, from, after, to, q, t, after_stage(q, t, of)) by {
        assert(at_work(k, from, q, t) && sees(q, w));
    }
}

/// Of one that reads beyond its row nothing is claimed.
pub(in crate::kql) proof fn lemma_beyond_open(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        of.is matches Does::Apply(_, stages, _) && reads_beyond_row(
            names_of_query(*k.names),
            stages@,
        ),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    reveal(walks_stage_by);
}

/// What the choice of a path promises: of every `mv-apply` that is covered it makes a table,
/// and what that gives, the meaning allows.
pub(in crate::kql) open spec fn walks_chosen(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    made: Result<Table, Table>,
    s: Stage,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_applied(q, t, s) && ordered
            == order_is_read(q.names) ==> (made matches Ok(to) && carries(
            before,
            from,
            after,
            to,
            q,
            t,
            applied(q, t, s),
        ))
}

/// Such a stage gives its table in the place of the one before it.
#[verifier::spinoff_prover]
proof fn lemma_added_beside(q: Asked, t: Tabled, of: Stage)
    requires
        covers_added(q, t, of),
    ensures
        after_stage(q, t, of).beside == t.beside,
{
    hide(shape_step);
    hide(covers_where);
    hide(covers_extend);
    if of.is is Extend {
        assert(super::meaning::tables::extended(q, t, of).beside == t.beside);
    }
}

/// So do some of them.
pub(in crate::kql) proof fn lemma_adds_beside(q: Asked, t: Tabled, of: Seq<Stage>, n: nat)
    requires
        covers_adds(q, t, of),
        n <= of.len(),
    ensures
        after_stages(q, t, of, n).beside == t.beside,
    decreases n,
{
    hide(after_stage);
    hide(covers_added);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_adds_beside(q, t, of, m);
        assert(covers_added(q, after_stages(q, t, of, m), of[m as int]));
        lemma_added_beside(q, after_stages(q, t, of, m), of[m as int]);
    }
}

/// The walk of the expansion and that of the stages of `where` and `extend`, at one table, is a
/// step to the table that those stages make.
pub(in crate::kql) proof fn lemma_walk_adds(
    ordered: bool,
    k: Kql,
    from: Table,
    k1: Kql,
    mid: Table,
    after: Kql,
    to: Table,
    adds: Seq<Stage>,
    q: Asked,
    w: World,
    t: Tabled,
    u: Tabled,
)
    requires
        carries(k, from, k1, mid, q, t, u),
        walks_stages(ordered, k1, mid, after, to, adds),
        after.s.large().len() >= k1.s.large().len(),
        at_work(k, from, q, t),
        sees(q, w),
        covers_adds(q, u, adds),
        after_stages(q, u, adds, adds.len()).stored == t.stored,
        u.beside == t.beside,
        ordered == order_is_read(q.names),
    ensures
        carries(k, from, after, to, q, t, after_stages(q, u, adds, adds.len())),
{
    hide(after_stages);
    hide(covers_added);
    let v = after_stages(q, u, adds, adds.len());
    lemma_adds_covered(q, u, adds);
    lemma_adds_beside(q, u, adds, adds.len());
    lemma_stages_at(ordered, k1, mid, after, to, adds, q, w, u);
    lemma_carried_on(k, from, k1, mid, after, to, q, t, u, v, v);
}

/// A plan that gives what one meaning allows gives what a wider one does.
proof fn lemma_gives_wider(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    v: Tabled,
    u: Tabled,
)
    requires
        gives(j, named, q, v),
        u.columns == v.columns,
        u.stored == v.stored,
        v.beside is None || u.beside == v.beside,
        forall|f: Fate<Seq<Record>>| #[trigger] (v.may)(f) ==> (u.may)(f),
    ensures
        gives(j, named, q, u),
{
    reveal(gives);
    assert forall|w: World, p: means::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        assert(gives_so(q, v, w, p, at));
        if let Ok(rows) = table(w, p, at) {
            let got = bare_rows(rows);
            assert forall|i: int| 0 <= i < got.len() implies fits_row(q, u, #[trigger] got[i]) by {
                assert(fits_row(q, v, got[i]));
            }
        }
    }
}

/// Whether these are outcomes of the lists, by the lists alone.
spec fn lists_come(q: Asked, t: Tabled, x: Expand, row: Record, vs: Seq<Fate<Value>>) -> bool {
    &&& vs.len() == x.lists@.len()
    &&& forall|k: int| 0 <= k < x.lists@.len() ==> #[trigger] comes_of(q, t, x, row, k, vs[k])
}

/// Whether this is an outcome of one of them.
spec fn comes_of(q: Asked, t: Tabled, x: Expand, row: Record, k: int, v: Fate<Value>) -> bool {
    match x.lists@[k].0.gives {
        Gives::Named(_, Some(e)) => super::meaning::value(on_row(q, t, row), e)(v),
        Gives::Unnamed(e) => super::meaning::value(on_row(q, t, row), e)(v),
        _ => false,
    }
}

/// The outcomes of a stage's lists are those of the lists.
proof fn lemma_lists_by(q: Asked, t: Tabled, s: Stage, x: Expand, row: Record, vs: Seq<Fate<Value>>)
    requires
        expand_of(s) == Some(x),
    ensures
        list_values(q, t, s, row, vs) == lists_come(q, t, x, row, vs),
{
    reveal_with_fuel(list_values, 2);
    if list_values(q, t, s, row, vs) {
        assert forall|k: int| 0 <= k < x.lists@.len() implies #[trigger] comes_of(
            q,
            t,
            x,
            row,
            k,
            vs[k],
        ) by {
            let v = vs[k];
        }
    }
    if lists_come(q, t, x, row, vs) {
        assert forall|k: int| 0 <= k < x.lists@.len() implies match x.lists@[k].0.gives {
            Gives::Named(_, Some(e)) => super::meaning::value(on_row(q, t, row), e)(
                #[trigger] vs[k],
            ),
            Gives::Unnamed(e) => super::meaning::value(on_row(q, t, row), e)(#[trigger] vs[k]),
            _ => false,
        } by {
            assert(comes_of(q, t, x, row, k, vs[k]));
        }
        // In a case that no list has, the goal names no outcome to look the fact up by.
        assert forall|k: int| 0 <= k < x.lists@.len() implies match (
        #[trigger] x.lists@[k]).0.gives {
            Gives::Named(_, Some(_)) => true,
            Gives::Unnamed(_) => true,
            _ => false,
        } by {
            assert(comes_of(q, t, x, row, k, vs[k]));
        }
        assert(list_values(q, t, s, row, vs));
    }
}

/// What a row expands to for one stage, it does for another with its lists.
proof fn lemma_expands_by(
    q: Asked,
    t: Tabled,
    x: Expand,
    of: Stage,
    other: Stage,
    row: Record,
    g: Fate<Seq<Record>>,
)
    requires
        expand_of(of) == Some(x),
        expand_of(other) == Some(x),
        names_once(t.columns, x),
        x.index is None,
        expands(q, t, of, row, g),
    ensures
        expands(q, t, other, row, g),
{
    reveal_with_fuel(expands, 2);
    let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        list_values(q, t, of, row, vs) && #[trigger] expansion(q, t, x, row, vs, cs, g);
    lemma_lists_by(q, t, of, x, row, vs);
    lemma_lists_by(q, t, other, x, row, vs);
    lemma_expands(q, t, other, row, vs, cs, g);
}

/// A covered `mv-apply` expands as `mv-expand` of its lists does.
pub(in crate::kql) proof fn lemma_expands_alike(
    q: Asked,
    t: Tabled,
    x: Expand,
    s: Stage,
    other: Stage,
)
    requires
        s.is matches Does::Apply(of, _, _) && of == x,
        other.is == Does::Expand(x),
        !x.as_arrays,
        names_once(t.columns, x),
        x.index is None,
    ensures
        expanded(q, t, other) == expanded(q, t, s),
        after_stage(q, t, other) == expanded(q, t, s),
{
    assert forall|rows: Seq<Record>| #[trigger]
        expand_rows(q, t, other)(rows) == expand_rows(q, t, s)(rows) by {
        assert forall|i: int, g: Fate<Seq<Record>>| #[trigger]
            expand_at(q, t, other, rows)(i, g) == expand_at(q, t, s, rows)(i, g) by {
            let row = rows[i];
            if expands(q, t, other, row, g) {
                lemma_expands_by(q, t, x, other, s, row, g);
            }
            if expands(q, t, s, row, g) {
                lemma_expands_by(q, t, x, s, other, row, g);
            }
        }
        assert(expand_at(q, t, other, rows) =~= expand_at(q, t, s, rows));
    }
    assert(expand_rows(q, t, other) =~= expand_rows(q, t, s));
}

/// What the `mv-expand` of a covered `mv-apply` needs to be a covered stage, of all that the cover
/// of the `mv-apply` says: on its own, since the solver spends its work on the rest.
#[verifier::spinoff_prover]
proof fn lemma_in_place_says(q: Asked, t: Tabled, x: Expand, s: Stage)
    requires
        s.is matches Does::Apply(of, _, _) && of == x,
        covers_applied_in_place(q, t, s),
    ensures
        names_once(t.columns, x),
        x.index is None,
        (covers_expand(q, t, x) && none_cast(x)) || covers_computed(q, t, x),
{
    reveal(covers_applied_in_place);
}

/// An `mv-expand` whose lists have names of their own, without a number, is read as it is.
#[verifier::spinoff_prover]
proof fn lemma_placed_as_is(t: Tabled, x: Expand)
    requires
        names_once(t.columns, x),
        x.index is None,
    ensures
        placed(t, x, true) == x,
{
}

/// Such an `mv-expand` is covered as its lists are.
#[verifier::spinoff_prover]
proof fn lemma_expand_covered(q: Asked, t: Tabled, x: Expand, s: Stage)
    requires
        s.is matches Does::Expand(of) && of == x,
        names_once(t.columns, x),
        x.index is None,
        (covers_expand(q, t, x) && none_cast(x)) || covers_computed(q, t, x),
    ensures
        covers_stage(q, t, s),
{
    lemma_placed_as_is(t, x);
}

/// The `mv-expand` of a covered `mv-apply` is a covered stage.
#[verifier::spinoff_prover]
proof fn lemma_applied_expand(q: Asked, t: Tabled, x: Expand, s: Stage, expands: Stage)
    requires
        s.is matches Does::Apply(of, _, _) && of == x,
        expands.is == Does::Expand(x),
        covers_applied_in_place(q, t, s),
    ensures
        covers_stage(q, t, expands),
{
    hide(covers_stage);
    lemma_in_place_says(q, t, x, s);
    lemma_expand_covered(q, t, x, expands);
}

/// What the `mv-expand` of an `mv-apply` that ends in a `project` needs, of all that its cover says.
#[verifier::spinoff_prover]
proof fn lemma_projected_says(q: Asked, t: Tabled, x: Expand, s: Stage)
    requires
        s.is matches Does::Apply(of, _, _) && of == x,
        covers_applied_projected(q, t, s),
        covers_list(q, t, s),
    ensures
        names_once(t.columns, x),
        x.index is None,
        !x.as_arrays,
        (covers_expand(q, t, x) && none_cast(x)) || covers_computed(q, t, x),
{
    hide(covers_computed);
    hide(covers_expand);
    hide(covers_adds);
    hide(covers_extend);
    hide(expanded);
    assert(x.lists@.len() == 1 && x.lists@[0].1 is None);
    assert(none_cast(x));
}

/// The `mv-expand` of such an `mv-apply` is a covered stage, and gives what the list expands to.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_expand(
    q: Asked,
    t: Tabled,
    x: Expand,
    s: Stage,
    expands: Stage,
)
    requires
        s.is matches Does::Apply(of, _, _) && of == x,
        expands.is == Does::Expand(x),
        covers_applied_projected(q, t, s),
        covers_list(q, t, s),
    ensures
        covers_stage(q, t, expands),
        after_stage(q, t, expands) == expanded(q, t, s),
{
    hide(covers_stage);
    hide(after_stage);
    hide(covers_applied_projected);
    lemma_projected_says(q, t, x, s);
    lemma_expand_covered(q, t, x, expands);
    lemma_expands_alike(q, t, x, s, expands);
}

/// What the meaning says of the two stages, where the proof covers the `mv-apply`.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_applied_tables(
    q: Asked,
    t: Tabled,
    x: Expand,
    stages: Seq<Stage>,
    s: Stage,
    expands: Stage,
)
    requires
        s.is matches Does::Apply(of, then, _) && of == x && then@ == stages,
        expands.is == Does::Expand(x),
        covers_applied_in_place(q, t, s),
    ensures
        covers_stage(q, t, expands),
        after_stage(q, t, expands) == expanded(q, t, s),
        covers_stages(q, expanded(q, t, s), stages, stages.len()),
        applied(q, t, s).open == after_stages(q, expanded(q, t, s), stages, stages.len()).open,
        after_stages(q, expanded(q, t, s), stages, stages.len()).stored == t.stored,
        applied(q, t, s).given == after_stages(q, expanded(q, t, s), stages, stages.len()).given,
        applied(q, t, s).columns == after_stages(
            q,
            expanded(q, t, s),
            stages,
            stages.len(),
        ).columns,
        applied(q, t, s).stored == after_stages(q, expanded(q, t, s), stages, stages.len()).stored,
        forall|f: Fate<Seq<Record>>| #[trigger]
            (after_stages(q, expanded(q, t, s), stages, stages.len()).may)(f) ==> (applied(
                q,
                t,
                s,
            ).may)(f),
{
    hide(covers_stage);
    reveal(covers_applied_in_place);
    let u = expanded(q, t, s);
    lemma_applied_expand(q, t, x, s, expands);
    lemma_adds_covered(q, u, stages);
    lemma_expands_alike(q, t, x, s, expands);
    lemma_applied_columns(q, t, s);
    lemma_given_stays(q, u, stages, stages.len());
    assert forall|f: Fate<Seq<Record>>| #[trigger]
        (after_stages(q, u, stages, stages.len()).may)(f) implies (applied(q, t, s).may)(f) by {
        lemma_covered_apply(q, t, s, f);
    }
}

/// One table's walk through both, from what each promises of it.
proof fn lemma_carried_on(
    k: Kql,
    from: Table,
    k1: Kql,
    mid: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
    v: Tabled,
    made: Tabled,
)
    requires
        carries(k, from, k1, mid, q, t, u),
        works(k1, mid, q, u) ==> carries(k1, mid, after, to, q, u, v),
        after.s.large().len() >= k1.s.large().len(),
        u.beside is None || u.beside == t.beside,
        v.beside is None || v.beside == made.beside,
        made.columns == v.columns,
        made.stored == v.stored,
        v.stored == t.stored,
        made.open == v.open,
        made.given == v.given,
        forall|f: Fate<Seq<Record>>| #[trigger] (v.may)(f) ==> (made.may)(f),
        at_work(k, from, q, t),
    ensures
        carries(k, from, after, to, q, t, made),
{
    if after.s.large().len() == k.s.large().len() {
        assert(works(k1, mid, q, u));
        assert(moves_on(k, after)) by {
            assert(moves_on(k, k1) && moves_on(k1, after));
        }
        assert(works(after, to, q, made));
        if had_room(k, after) && stands(k, from, q, t) && may_name(k, after, t) {
            if t.beside is Some {
                assert(k1.s.named() =~= k.s.named());
            }
            assert(had_room(k, k1));
            assert(stands(k1, mid, q, u));
            assert(stands(after, to, q, v));
            lemma_gives_wider(to.plan.formal(), after.s.named(), q, v, made);
        }
    }
}

/// What the stages' walk promises of one.
#[verifier::spinoff_prover]
proof fn lemma_stages_at(
    ordered: bool,
    k: Kql,
    mid: Table,
    after: Kql,
    to: Table,
    stages: Seq<Stage>,
    q: Asked,
    w: World,
    u: Tabled,
)
    requires
        walks_stages(ordered, k, mid, after, to, stages),
        sees(q, w),
        covers_stages(q, u, stages, stages.len()),
        ordered == order_is_read(q.names),
    ensures
        works(k, mid, q, u) ==> carries(
            k,
            mid,
            after,
            to,
            q,
            u,
            after_stages(q, u, stages, stages.len()),
        ),
{
}

/// The walk of either expansion and that of the stages, at one table.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_applied_at(
    ordered: bool,
    k: Kql,
    from: Table,
    k1: Kql,
    mid: Table,
    after: Kql,
    to: Table,
    x: Expand,
    stages: Seq<Stage>,
    s: Stage,
    expands: Stage,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        s.is matches Does::Apply(of, then, _) && of == x && then@ == stages,
        expands.is == Does::Expand(x),
        carries(k, from, k1, mid, q, t, expanded(q, t, s)),
        walks_stages(ordered, k1, mid, after, to, stages),
        after.s.large().len() >= k1.s.large().len(),
        at_work(k, from, q, t),
        sees(q, w),
        covers_applied_in_place(q, t, s),
        ordered == order_is_read(q.names),
    ensures
        carries(k, from, after, to, q, t, applied(q, t, s)),
{
    lemma_applied_tables(q, t, x, stages, s, expands);
    let u = expanded(q, t, s);
    let v = after_stages(q, u, stages, stages.len());
    lemma_stages_at(ordered, k1, mid, after, to, stages, q, w, u);
    lemma_beside_on(q, u, stages, stages.len());
    assert(applied(q, t, s).beside == t.beside);
    lemma_carried_on(k, from, k1, mid, after, to, q, t, u, v, applied(q, t, s));
}

/// The same stage is covered whichever way its list is expanded, so that [`walks_chosen`] says
/// something: over a table whose `l` holds null or a list that is not of one element, and that
/// has nothing called as the column that the lowering may set the list in.
proof fn check_a_plain_apply_is_covered(q: Asked, t: Tabled, s: Stage, b: Text, l: Text)
    requires
        is_plain_where(t, s, b, l),
        s.is matches Does::Apply(x, _, _) && !x.copied && (
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing),
        !has_column(t.columns, as_list(l)),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
                ==> lists_or_null(column(Value::Map(#[trigger] rows[i]), l)) && !holds(
                rows[i],
                as_list(l),
            ),
    ensures
        covers_applied(q, t, s),
{
    check_a_plain_apply_is_covered_in_place(q, t, s, b, l);
    reveal_with_fuel(found, 3);
    if let Does::Apply(x, _, _) = s.is {
        assert(list_of(x.lists@[0].0) == Some(l));
        assert(found(t.columns, l) == Some(Type::Dyn));
        assert(doubled(l) == l);
        assert(covers_applied_list(q, t, x));
        assert(is_list(t.columns, x.lists@[0]));
        assert(are_lists(t.columns, x));
    }
}

/// `a[0].b`, of the name `a`.
spec fn is_a_member_of_an_element(e: Expr, a: Text) -> bool {
    e.says matches Says::Member(of, _) && (of.says matches Says::Index(list, i) && ({
        &&& list.says matches Says::Name(n) && n.text@ == a && n.stands is Nothing
        &&& i.says matches Says::Literal(l) && (l.value matches Some((c, ty)) && c is Int && ty
            == Type::Long)
    }))
}

/// `mv-apply x = a[0].b on (where c)` meets what is asked of it, where `a` is a `dynamic`
/// column, over a table that has no column of the lowering's own. What is asked of the
/// `where` over the elements is a premise here, as it is of [`covers_apply`].
#[verifier::spinoff_prover]
proof fn check_a_member_of_an_element_is_covered(
    q: Asked,
    t: Tabled,
    x: Expand,
    s: Stage,
    e: Expr,
    a: Text,
)
    requires
        s.is matches Does::Apply(of, _, _) && of == x,
        s.is matches Does::Apply(_, stages, _) && covers_adds(q, expanded(q, t, s), stages@),
        covers_apply(q, t, s),
        !x.copied && !x.as_arrays && x.limit is None && x.index is None,
        x.lists@.len() == 1 && x.lists@[0].1 is None,
        x.lists@[0].0.gives matches Gives::Named(new, Some(value)) && value == e && doubled(new@)
            == new@,
        is_a_member_of_an_element(e, a),
        found(t.columns, a) == Some(Type::Dyn) && doubled(a) == a,
        !has_column(t.columns, hides_as(x, 0)),
        exists|row: Record| #[trigger] fits_row(q, t, row),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() ==> holds_none(
                x,
                #[trigger] rows[i],
            ),
    ensures
        covers_applied(q, t, s),
{
    // What the stages are and what the expansion gives are the same word on both sides.
    hide(covers_apply);
    hide(covers_adds);
    hide(covers_expand);
    hide(expanded);
    hide(values_covered);
    assert forall|row: Record| #[trigger] values_covered(q, t, x, row) by {
        check_a_member_values(q, t, x, e, a, row);
    }
    check_its_names(q, t, x, e);
    assert(exists|row: Record| #[trigger] fits_row(q, t, row) && values_covered(q, t, x, row)) by {
        let row = choose|row: Record| #[trigger] fits_row(q, t, row);
        assert(values_covered(q, t, x, row));
    }
    assert forall|y: Expand| #[trigger] reads_hidden(x, y) implies covers_expand(
        q,
        listed_table(q, t, x),
        y,
    ) by {
        check_its_column_is_covered(q, t, x, y);
    }
    assert(covers_computed(q, t, x));
    assert(!are_lists(t.columns, x)) by {
        assert(!is_list(t.columns, x.lists@[0]));
    }
    assert(is_whole_value(t.columns, x));
    reveal(covers_applied_in_place);
}

/// The one value of such a stage is covered at any row.
#[verifier::spinoff_prover]
proof fn check_a_member_values(q: Asked, t: Tabled, x: Expand, e: Expr, a: Text, row: Record)
    requires
        x.lists@.len() == 1,
        x.lists@[0].0.gives matches Gives::Named(_, Some(value)) && value == e,
        is_a_member_of_an_element(e, a),
        found(t.columns, a) == Some(Type::Dyn) && doubled(a) == a,
    ensures
        values_covered(q, t, x, row),
{
    check_a_member_of_an_element(on_row(q, t, row), e, a);
}

/// Such a value is covered on any row.
proof fn check_a_member_of_an_element(q: Asked, e: Expr, a: Text)
    requires
        q.group is None,
        is_a_member_of_an_element(e, a),
        found(q.columns, a) == Some(Type::Dyn) && doubled(a) == a,
    ensures
        asks(q, e),
        type_of(q, e) == Type::Dyn,
{
    if let Says::Member(of, _) = e.says {
        if let Says::Index(list, i) = of.says {
            check_a_dynamic_name(q, *list, a);
            check_a_whole_number(q, *i);
            check_an_element_of_one(q, *of, *list, *i);
        }
        assert(asks(q, e)) by {
            reveal_with_fuel(asks, 2);
        }
        assert(type_of(q, e) == Type::Dyn) by {
            reveal_with_fuel(type_of, 2);
        }
    }
}

/// The element of that column.
#[verifier::spinoff_prover]
proof fn check_an_element_of_one(q: Asked, of: Expr, list: Expr, i: Expr)
    requires
        of.says matches Says::Index(x, y) && *x == list && *y == i,
        asks(q, list),
        type_of(q, list) == Type::Dyn,
        constant(q, list) is None,
        !written_here(q, list),
        asks(q, i),
        type_of(q, i) == Type::Long,
        constant(q, i) matches Some(Value::Int(_)),
    ensures
        asks(q, of),
        type_of(q, of) == Type::Dyn,
        constant(q, of) is None,
        !written_here(q, of),
{
    assert(asks(q, of)) by {
        reveal_with_fuel(asks, 2);
    }
    assert(type_of(q, of) == Type::Dyn) by {
        reveal_with_fuel(type_of, 2);
    }
    assert(constant(q, of) is None) by {
        reveal_with_fuel(constant, 2);
    }
    assert(!written_here(q, of)) by {
        reveal_with_fuel(written_here, 2);
    }
}

/// The column's name.
#[verifier::spinoff_prover]
proof fn check_a_dynamic_name(q: Asked, list: Expr, a: Text)
    requires
        q.group is None,
        list.says matches Says::Name(n) && n.text@ == a && n.stands is Nothing,
        found(q.columns, a) == Some(Type::Dyn) && doubled(a) == a,
    ensures
        asks(q, list),
        type_of(q, list) == Type::Dyn,
        constant(q, list) is None,
        !written_here(q, list),
{
    assert(asks(q, list)) by {
        reveal_with_fuel(asks, 2);
    }
    assert(type_of(q, list) == Type::Dyn) by {
        reveal_with_fuel(type_of, 2);
    }
    assert(constant(q, list) is None) by {
        reveal_with_fuel(constant, 2);
    }
    assert(!written_here(q, list)) by {
        reveal_with_fuel(written_here, 2);
    }
}

/// A whole number that the query writes.
#[verifier::spinoff_prover]
proof fn check_a_whole_number(q: Asked, i: Expr)
    requires
        i.says matches Says::Literal(l) && (l.value matches Some((c, ty)) && c is Int && ty
            == Type::Long),
    ensures
        asks(q, i),
        type_of(q, i) == Type::Long,
        constant(q, i) matches Some(Value::Int(_)),
{
    assert(asks(q, i)) by {
        reveal_with_fuel(asks, 2);
    }
    assert(type_of(q, i) == Type::Long) by {
        reveal_with_fuel(type_of, 2);
    }
    assert(constant(q, i) matches Some(Value::Int(_))) by {
        reveal_with_fuel(constant, 2);
    }
}

/// `covers_stage` takes that `mv-apply`, so that the stage's walk says something of it: where
/// nothing of it reads beyond its row, which is asked and, uninterpreted, shown of none.
proof fn check_a_plain_apply_is_a_covered_stage(q: Asked, t: Tabled, s: Stage, b: Text, l: Text)
    requires
        is_plain_where(t, s, b, l),
        s.is matches Does::Apply(x, _, _) && !x.copied && (
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing),
        s.is matches Does::Apply(_, stages, _) && !reads_beyond_row(q.names, stages@),
        !has_column(t.columns, as_list(l)),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
                ==> lists_or_null(column(Value::Map(#[trigger] rows[i]), l)) && !holds(
                rows[i],
                as_list(l),
            ),
    ensures
        covers_stage(q, t, s),
{
    check_a_plain_apply_is_covered(q, t, s, b, l);
}

/// `T | mv-apply l on (where b)` is covered as a stage: that nothing reads beyond the row is
/// proved of its names and its condition, and not asked.
proof fn check_the_names_of_a_plain_apply_read_nothing(s: Stage)
    requires
        s.is matches Does::Apply(_, stages, _) && stages@.len() == 1 && (
        stages@[0].is matches Does::Where(Some(e)) && e.says is Name),
    ensures
        s.is matches Does::Apply(_, stages, _) && !reads_beyond_row(
            set!["T"@, "l"@, "b"@],
            stages@,
        ),
{
    reveal_strlit("T");
    reveal_strlit("l");
    reveal_strlit("b");
    reveal_strlit("prev");
    reveal_strlit("next");
    reveal_strlit("row_");
    assert forall|n: Text| #[trigger] set!["T"@, "l"@, "b"@].contains(n) implies !reads_around_name(
        n,
    ) by {
        assert(n.len() == 1);
    }
}

/// The plain list of it is one that `mv-expand` covers.
#[verifier::spinoff_prover]
proof fn check_a_plain_list_expands(q: Asked, t: Tabled, s: Stage, b: Text, l: Text)
    requires
        is_plain_where(t, s, b, l),
        s.is matches Does::Apply(x, _, _) && !x.copied && (
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing),
    ensures
        s.is matches Does::Apply(x, _, _) && covers_expand(q, t, x),
{
    reveal_with_fuel(found, 3);
    if let Does::Apply(x, _, _) = s.is {
        assert(found(t.columns, l) == Some(Type::Dyn));
        assert(doubled(l) == l);
        assert(is_list(t.columns, x.lists@[0]));
        assert forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i
                < rows.len() implies no_list_of_one(x, #[trigger] rows[i]) by {}
    }
}

/// A column set to the type that it has leaves the columns as they are.
proof fn lemma_set_as_it_was(columns: Seq<(Text, Type)>, name: Text, ty: Type, i: int)
    requires
        0 <= i < columns.len(),
        columns[i].0 == name,
        forall|j: int|
            0 <= j < columns.len() && (#[trigger] columns[j]).0 == name ==> columns[j].1 == ty,
    ensures
        set_column(columns, name, ty) == columns,
{
    assert(has_column(columns, name));
    assert(set_column(columns, name, ty) =~= columns);
}

/// Its elements stand in the column of the list, so the columns stay.
#[verifier::spinoff_prover]
proof fn check_an_expansion_in_place(q: Asked, t: Tabled, s: Stage, b: Text, l: Text)
    requires
        is_plain_where(t, s, b, l),
        s.is matches Does::Apply(x, _, _) && !x.copied && (
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing),
    ensures
        expanded(q, t, s).columns == t.columns,
        expanded(q, t, s).stored == t.stored,
        found(t.columns, b) == Some(Type::Bool),
        fits_row(q, expanded(q, t, s), Seq::empty()),
{
    reveal_with_fuel(found, 3);
    if let Does::Apply(x, _, _) = s.is {
        let u = expanded(q, t, s);
        assert(list_name(t, x.lists@[0].0) == Some(l));
        assert(u.columns == t.columns) by {
            assert(x.lists@.len() == 1 && x.index is None && x.lists@[0].1 is None);
            reveal_with_fuel(listed_columns, 2);
            assert(super::meaning::tables::expanded::names_once(t.columns, x)) by {
                reveal(super::meaning::tables::expanded::names_once);
            }
            let y = super::meaning::tables::expanded::placed(t, x, false);
            assert(y.lists == x.lists && y.index is None);
            assert(listed_columns(t, y, 0) == t.columns);
            assert(listed_columns(t, y, 1) == set_column(t.columns, l, Type::Dyn));
            assert(u.columns == listed_columns(t, y, 1));
            assert(t.columns[1].0 == l);
            lemma_set_as_it_was(t.columns, l, Type::Dyn, 1);
        }
    }
}

/// The parts of what is covered in place, of an `mv-apply` of a column.
proof fn lemma_in_place(q: Asked, t: Tabled, s: Stage)
    requires
        covers_apply(q, t, s),
        s.is matches Does::Apply(x, stages, _) && covers_expand(q, t, x) && none_cast(x)
            && covers_adds(q, expanded(q, t, s), stages@),
    ensures
        covers_applied_in_place(q, t, s),
{
    hide(covers_apply);
    hide(covers_expand);
    hide(covers_adds);
    hide(expanded);
    reveal(covers_applied_in_place);
}

/// `mv-apply l on (where b)` meets what the expansion in place asks, so that it says something:
/// `l` a column of lists as it came, `b` a `bool` beside it, whatever rows the table
/// may have. What `where` asks of rows is met by any row that fits, an empty one
/// among them, for it asks of the columns alone here.
#[verifier::spinoff_prover]
proof fn check_a_plain_apply_is_covered_in_place(q: Asked, t: Tabled, s: Stage, b: Text, l: Text)
    requires
        is_plain_where(t, s, b, l),
        s.is matches Does::Apply(x, _, _) && !x.copied && (
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing),
    ensures
        covers_applied_in_place(q, t, s),
{
    hide(covers_adds);
    hide(covers_expand);
    hide(covers_apply);
    hide(expanded);
    check_where_covered(q, t, s, b, l);
    check_a_plain_list_expands(q, t, s, b, l);
    check_an_expansion_in_place(q, t, s, b, l);
    if let Does::Apply(x, stages, _) = s.is {
        assert(doubled(b) == b);
        check_a_where_is_covered(q, expanded(q, t, s), stages@, b);
        assert(none_cast(x));
        lemma_in_place(q, t, s);
    }
}

/// A `where` of a `bool` column is covered over any table that has it: what it asks of rows
/// is met by an empty one, for it asks of the columns alone here.
proof fn check_a_where_is_covered(q: Asked, u: Tabled, of: Seq<Stage>, b: Text)
    requires
        of.len() == 1,
        of[0].is matches Does::Where(Some(w)) && w.says matches Says::Name(m) && m.text@ == b,
        found(u.columns, b) == Some(Type::Bool),
        u.stored == Map::<Text, Text>::empty() && doubled(b) == b,
        fits_row(q, u, Seq::empty()),
    ensures
        covers_adds(q, u, of),
{
    assert forall|i: int| 0 <= i < of.len() implies covers_added(
        q,
        after_stages(q, u, of, i as nat),
        #[trigger] of[i],
    ) by {
        assert(after_stages(q, u, of, 0) == u);
        if let Does::Where(Some(w)) = of[0].is {
            let none: Record = Seq::empty();
            let rows = seq![none];
            assert forall|got: Seq<Record>, j: int|
                #![auto]
                asks_a_bool(at_row(q, u, got, j), w) by {
                assert(at_row(q, u, got, j).columns == u.columns);
            }
            assert(all_fit(q, u, rows));
            assert(asks_a_bool(at_row(q, u, rows, 0), w));
            assert(covers_where(q, u, w));
        }
    }
}

/// The columns over the elements of such a stage have its `bool`.
proof fn check_the_adds_beside(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        s.is matches Does::Apply(_, stages, _) && covers_adds(q, expanded(q, t, s), stages@),
{
    lemma_beside_columns(t, s, b, l, new);
    if let Does::Apply(x, stages, _) = s.is {
        assert(well_listed(t, x));
        assert(names_once(t.columns, x)) by {
            reveal(names_once);
        }
        assert(expanded(q, t, s).columns == set_column(t.columns, new, Type::Dyn));
        let u = expanded(q, t, s);
        assert(fits_row(q, u, Seq::empty())) by {
            reveal_with_fuel(found, 4);
        }
        check_a_where_is_covered(q, u, stages@, b);
    }
}

/// `mv-apply x = l on (where b)` is covered too.
#[verifier::spinoff_prover]
proof fn check_a_renamed_apply_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    b: Text,
    l: Text,
    new: Text,
    e: Expr,
)
    requires
        is_where_beside(t, s, b, l, new),
        s.is matches Does::Apply(x, _, _) && !x.copied && (x.lists@[0].0.gives matches Gives::Named(
            _,
            Some(value),
        ) && value == e),
        e.says matches Says::Name(n) && n.text@ == l && n.stands is Nothing,
        doubled(l) == l && doubled(new) == new,
        !has_column(t.columns, as_list(new)),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
                ==> lists_or_null(column(Value::Map(#[trigger] rows[i]), l)) && !holds(
                rows[i],
                as_list(new),
            ),
    ensures
        covers_applied(q, t, s),
{
    reveal_with_fuel(found, 3);
    assert(found(t.columns, l) == Some(Type::Dyn));
    if let Does::Apply(x, stages, _) = s.is {
        assert(stays_on(q, t, s)) by {
            assert forall|row: Record, f: Fate<Value>| #[trigger]
                value(on_row(q, t, row), e)(f) implies f != Err::<Value, Stop>(Stop::Off) by {
                assert(found(on_row(q, t, row).columns, l) == Some(Type::Dyn));
            }
        }
        check_where_beside_covered(q, t, s, b, l, new);
        check_the_adds_beside(q, t, s, b, l, new);
        assert(list_of(x.lists@[0].0) == Some(l));
        assert(name_of(x.lists@[0].0) == new);
        assert(is_list(t.columns, x.lists@[0]));
        assert(are_lists(t.columns, x));
        assert(covers_expand(q, t, x)) by {
            assert forall|rows: Seq<Record>, i: int|
                (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i
                    < rows.len() implies no_list_of_one(x, #[trigger] rows[i]) by {}
        }
        assert(covers_applied_list(q, t, x));
        assert(none_cast(x));
        assert(covers_apply(q, t, s));
        lemma_in_place(q, t, s);
    }
}

/// `mv-apply x = l[0].p on (where b)` is covered: nothing of it is asked to be shown.
#[verifier::spinoff_prover]
proof fn check_a_member_beside_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    b: Text,
    l: Text,
    new: Text,
    e: Expr,
)
    requires
        is_where_beside(t, s, b, l, new),
        s.is matches Does::Apply(x, _, _) && !x.copied && (x.lists@[0].0.gives matches Gives::Named(
            _,
            Some(value),
        ) && value == e),
        is_a_member_of_an_element(e, l),
        doubled(l) == l && doubled(new) == new,
        !has_column(t.columns, as_list(new)),
        exists|row: Record| #[trigger] fits_row(q, t, row),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() ==> !holds(
                #[trigger] rows[i],
                as_list(new),
            ),
    ensures
        covers_applied(q, t, s),
{
    reveal_with_fuel(found, 3);
    assert(found(t.columns, l) == Some(Type::Dyn));
    if let Does::Apply(x, _, _) = s.is {
        assert(stays_on(q, t, s)) by {
            assert forall|row: Record, f: Fate<Value>| #[trigger]
                value(on_row(q, t, row), e)(f) implies f != Err::<Value, Stop>(Stop::Off) by {
                assert(found(on_row(q, t, row).columns, l) == Some(Type::Dyn));
                check_a_member_stays_on(on_row(q, t, row), e, l, f);
            }
        }
        check_where_beside_covered(q, t, s, b, l, new);
        check_the_adds_beside(q, t, s, b, l, new);
        assert(name_of(x.lists@[0].0) == new);
        check_a_member_of_an_element_is_covered(q, t, x, s, e, l);
        assert(!are_lists(t.columns, x)) by {
            assert(!is_list(t.columns, x.lists@[0]));
        }
        assert(is_whole_value(t.columns, x));
    }
}

/// Whether none of the outcomes is a stop.
spec fn all_come(of: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger] of(f) ==> f is Ok
}

/// What is made of values that come, by what comes of each, comes.
proof fn lemma_bind_comes(first: Comes, next: spec_fn(Value) -> Comes)
    requires
        all_come(first),
        forall|v: Value| all_come(#[trigger] next(v)),
    ensures
        all_come(bind(first, next)),
{
    assert forall|r: Fate<Value>| #[trigger] bind(first, next)(r) implies r is Ok by {
        let f = choose|f: Fate<Value>| #[trigger]
            first(f) && match f {
                Ok(v) => next(v)(r),
                Err(stop) => r == Err::<Value, Stop>(stop),
            };
        assert(all_come(next(f->Ok_0)));
    }
}

/// So is a function of such a value.
proof fn lemma_mapped_comes(of: Comes, make: spec_fn(Value) -> Value)
    requires
        all_come(of),
    ensures
        all_come(mapped(of, make)),
{
    let next = |v: Value| just(make(v));
    assert forall|v: Value| all_come(#[trigger] next(v)) by {}
    lemma_bind_comes(of, next);
}

/// And each way in which it is read.
proof fn lemma_readings_come(of: Comes, ty: Type, written: bool, as_list: bool)
    requires
        all_come(of),
    ensures
        all_come(readings(of, ty, written, as_list)),
{
    assert forall|f: Fate<Value>| #[trigger]
        readings(of, ty, written, as_list)(f) implies f is Ok by {
        if loose(ty) && !written {
            let g = choose|g: Fate<Value>| #[trigger]
                of(g) && match g {
                    Ok(v) => f matches Ok(u) && reading(v, as_list, u),
                    Err(stop) => f == Err::<Value, Stop>(stop),
                };
            assert(g is Ok);
        }
    }
}

/// An element at a whole number of values that come, comes.
proof fn lemma_element_comes(a: Comes, at: Comes, n: int)
    requires
        all_come(a),
        forall|f: Fate<Value>| #[trigger] at(f) ==> f == Ok::<Value, Stop>(Value::Int(n)),
    ensures
        all_come(indexed(a, Type::Dyn, false, at)),
{
    let inner = |v: Value|
        |k: Value|
            match one(k) {
                Value::Str(name) => member(just(v), Type::Dyn, false, name),
                Value::Int(n) => mapped(
                    readings(just(v), Type::Dyn, false, true),
                    |u: Value| element(u, n),
                ),
                Value::Bool(b) => mapped(
                    readings(just(v), Type::Dyn, false, true),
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
            };
    let next = |v: Value| bind(at, inner(v));
    assert forall|v: Value| all_come(#[trigger] next(v)) by {
        assert(all_come(just(v)));
        lemma_readings_come(just(v), Type::Dyn, false, true);
        let picked = mapped(readings(just(v), Type::Dyn, false, true), |u: Value| element(u, n));
        lemma_mapped_comes(readings(just(v), Type::Dyn, false, true), |u: Value| element(u, n));
        assert forall|r: Fate<Value>| #[trigger] next(v)(r) implies r is Ok by {
            let f = choose|f: Fate<Value>| #[trigger]
                at(f) && match f {
                    Ok(k) => inner(v)(k)(r),
                    Err(stop) => r == Err::<Value, Stop>(stop),
                };
            assert(f == Ok::<Value, Stop>(Value::Int(n)));
            assert(one(Value::Int(n)) == Value::Int(n));
            assert(inner(v)(Value::Int(n)) == picked);
        }
    }
    lemma_bind_comes(a, next);
    assert(indexed(a, Type::Dyn, false, at) =~= bind(a, next));
}

/// The value `a[0].b` comes to no stop.
#[verifier::spinoff_prover]
proof fn check_a_member_stays_on(q: Asked, e: Expr, a: Text, f: Fate<Value>)
    requires
        q.group is None,
        is_a_member_of_an_element(e, a),
        found(q.columns, a) == Some(Type::Dyn) && doubled(a) == a,
        value(q, e)(f),
    ensures
        f != Err::<Value, Stop>(Stop::Off),
{
    if let Says::Member(of, name) = e.says {
        if let Says::Index(list, i) = of.says {
            check_a_dynamic_name(q, *list, a);
            check_a_whole_number(q, *i);
            check_an_element_of_one(q, *of, *list, *i);
            assert(all_come(value(q, *list))) by {
                assert(value(q, *list) == read(q, a, Type::Dyn));
                let held = column(Value::Map(q.row), kept_as(q.stored, a));
                assert(all_come(just(held)));
                lemma_readings_come(just(held), Type::Dyn, false, false);
            }
            let n = constant(q, *i)->0->Int_0;
            assert forall|g: Fate<Value>| #[trigger] value(q, *i)(g) implies g == Ok::<Value, Stop>(
                Value::Int(n),
            ) by {
                reveal_with_fuel(constant, 2);
            }
            lemma_element_comes(value(q, *list), value(q, *i), n);
            assert(value(q, *of) == indexed(value(q, *list), Type::Dyn, false, value(q, *i)));
            lemma_readings_come(value(q, *of), Type::Dyn, false, false);
            lemma_mapped_comes(
                readings(value(q, *of), Type::Dyn, false, false),
                |v: Value| property(v, name@),
            );
            assert(value(q, e) == member(value(q, *of), Type::Dyn, false, name@));
        }
    }
}

} // verus!
