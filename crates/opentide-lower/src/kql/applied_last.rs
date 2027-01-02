//! The last node of the plan that expands `mv-apply`'s list from a column of its own (#5243): a
//! `map` without that column. It gives what KQL's meaning allows of the expansion.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, as_map, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, holds, in_order, one, over, with};
use vstd::prelude::*;

use super::Kql;
use super::abreast::{all_without, lemma_drop_here};
use super::applied_plan::{
    covers_applied_list, is_applied_by, is_applied_column, lemma_applied_first,
    lemma_applied_second,
};
use super::beside::{lemma_without, without};
use super::computed::{
    all_hidden, as_list, came, comes_as, fitting, hides_as, lemma_as_list, lemma_came,
    lemma_same_stop, lemma_through, list_value, listed_at, listed_so, listed_table, lists_come,
    reads_hidden, through, with_lists,
};
use super::extended::lemma_found_set;
use super::frame::{had_room, known};
use super::meaning::tables::expanded::{
    expand_at, expand_of, expand_rows, expanded, expanded_row, expands, expansion, list_name,
    list_values, listed_columns, listed_row, longest, names_once, rows_expanded, well_listed,
};
use super::meaning::tables::rows::{picks, row_by_row, set_column, then};
use super::meaning::tables::{after, count_of, on_row};
use super::meaning::{Asked, Tabled, found, kept_as};
use super::spread::{
    held, held_at, held_row, held_rows, held_table, lemma_expands, list_of, name_of, values_held,
};
use super::staged::{
    all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands,
    stood,
};
use super::tree::{Expand, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::lemma_drops;
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair, says_plan};
use crate::told::applied::{lemma_keys, lemma_same_columns, lemma_with_in_order, lemma_with_map};
use crate::told::outcomes;

verus! {

/// The column that the lowering sets the one list in.
spec fn hidden_of(x: Expand) -> Text {
    as_list(name_of(x.lists@[0].0))
}

/// A column set beside one that the row has not goes with the drop of that one alone.
proof fn lemma_dropped_beside(row: Record, h: Text, v: Value, name: Text, c: Value)
    requires
        in_order(row),
        !holds(row, h),
        h != name,
    ensures
        without(with(with(row, h, v), name, c), seq![h]) == with(row, name, c),
{
    let once = with(row, h, v);
    let twice = with(once, name, c);
    lemma_with_in_order(row, h, v);
    lemma_with_in_order(once, name, c);
    lemma_with_in_order(row, name, c);
    lemma_with_map(row, h, v);
    lemma_with_map(once, name, c);
    lemma_with_map(row, name, c);
    let less = without(twice, seq![h]);
    let g = |n: Text| seq![h].contains(n);
    lemma_without(twice, seq![h]);
    crate::told::applied::lemma_less_map(twice, g);
    lemma_keys(row, h);
    assert(seq![h][0] == h);
    assert forall|n: Text| #[trigger] g(n) == (n == h) by {}
    assert(as_map(twice).dom().filter(g) =~= set![h]);
    assert(less == crate::told::applied::less(twice, g));
    assert(as_map(less) =~= as_map(with(row, name, c)));
    lemma_same_columns(less, with(row, name, c));
}

/// Each row of some, of those that another gives, without a column.
proof fn lemma_each_dropped(
    gone: Seq<Text>,
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|j: int| 0 <= j < n ==> #[trigger] g(j) == super::hidden::dropped_all(gone, f(j)),
    ensures
        each_row(n, g) == super::hidden::dropped_all(gone, each_row(n, f)),
    decreases n,
{
    if n == 0 {
        assert(all_without(Seq::empty(), gone) =~= Seq::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_each_dropped(gone, m, f, g);
        assert(g(m as int) == super::hidden::dropped_all(gone, f(m as int)));
        if let (Ok(done), Ok(more)) = (each_row(m, f), f(m as int)) {
            assert(all_without(done + more, gone) =~= all_without(done, gone) + all_without(
                more,
                gone,
            ));
        }
    }
}

/// Rows that are each there are there together.
proof fn lemma_each_there(n: nat, f: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        forall|j: int| 0 <= j < n ==> (#[trigger] f(j)) is Ok,
    ensures
        each_row(n, f) is Ok,
    decreases n,
{
    if n > 0 {
        lemma_each_there((n - 1) as nat, f);
        assert(f(n - 1) is Ok);
    }
}

/// An outcome of the list at a row, as the first `map` reads it, is one of the stage's.
proof fn lemma_list_value(q: Asked, t: Tabled, x: Expand, s: Stage, row: Record, v: Fate<Value>)
    requires
        covers_applied_list(q, t, x),
        expand_of(s) == Some(x),
        super::meaning::value(on_row(q, t, row), list_value(x, 0))(v),
    ensures
        list_values(q, t, s, row, seq![v]),
{
    reveal_with_fuel(list_values, 2);
}

/// One row that it expands to, without the hidden column.
#[verifier::spinoff_prover]
proof fn lemma_one_dropped(
    u: Tabled,
    t: Tabled,
    x: Expand,
    y: Expand,
    row: Record,
    v: Value,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
)
    requires
        x.lists@.len() == 1 && y.lists@.len() == 1,
        list_name(u, y.lists@[0].0) == Some(name_of(x.lists@[0].0)),
        list_name(t, x.lists@[0].0) == Some(name_of(x.lists@[0].0)),
        u.stored == t.stored,
        t.stored == Map::<Text, Text>::empty(),
        x.index is None,
        y.index is None,
        hidden_of(x) != name_of(x.lists@[0].0),
        in_order(row),
        !holds(row, hidden_of(x)),
    ensures
        rows_expanded(t, x, row, cs, 1)(j) == super::hidden::dropped_all(
            all_hidden(x),
            rows_expanded(u, y, with(row, hidden_of(x), v), cs, 1)(j),
        ),
{
    let (name, h, gone) = (name_of(x.lists@[0].0), hidden_of(x), all_hidden(x));
    let urow = with(row, h, v);
    let c = cs[0][j]->Ok_0;
    assert(gone =~= seq![h]);
    reveal_with_fuel(listed_row, 2);
    assert(expanded_row(u, y, urow, cs, j, 1) == with(urow, name, c));
    assert(expanded_row(t, x, row, cs, j, 1) == with(row, name, c));
    lemma_dropped_beside(row, h, v, name, c);
    assert(all_without(seq![with(urow, name, c)], gone) =~= seq![with(row, name, c)]);
}

/// What one list expands to whose elements are taken as they are, with no limit.
spec fn one_list_gives(
    t: Tabled,
    x: Expand,
    row: Record,
    l: Seq<Value>,
    cs: Seq<Seq<Fate<Value>>>,
    g: Fate<Seq<Record>>,
) -> bool {
    &&& cs.len() == 1 && cs[0].len() == l.len()
    &&& forall|j: int|
        0 <= j < l.len() ==> super::meaning::tables::expanded::as_it_is(l[j])(#[trigger] cs[0][j])
    &&& g == each_row(l.len(), rows_expanded(t, x, row, cs, 1))
}

/// Such an expansion is what it says.
#[verifier::spinoff_prover]
proof fn lemma_one_list(
    q: Asked,
    t: Tabled,
    x: Expand,
    row: Record,
    v: Value,
    cs: Seq<Seq<Fate<Value>>>,
    g: Fate<Seq<Record>>,
)
    requires
        x.lists@.len() == 1,
        x.lists@[0].1 is None,
        x.limit is None,
    ensures
        expansion(q, t, x, row, seq![Ok::<Value, Stop>(v)], cs, g) == one_list_gives(
            t,
            x,
            row,
            super::meaning::tables::expanded::elements(v, x.as_arrays),
            cs,
            g,
        ),
{
    hide(rows_expanded);
    hide(each_row);
    let vs = seq![Ok::<Value, Stop>(v)];
    let l = super::meaning::tables::expanded::elements(v, x.as_arrays);
    let lists = Seq::new(
        1,
        |k: int| super::meaning::tables::expanded::elements(vs[k]->Ok_0, x.as_arrays),
    );
    assert(lists =~= seq![l]);
    assert(vs[0] == Ok::<Value, Stop>(v));
    assert(count_of(after(q, t), x.limit) is None);
    assert(longest(lists, None) == l.len()) by {
        reveal_with_fuel(longest, 3);
        assert(lists.drop_last() =~= Seq::empty());
    }
    if expansion(q, t, x, row, vs, cs, g) {
        assert(cs[0].len() == l.len());
        assert forall|j: int| 0 <= j < l.len() implies super::meaning::tables::expanded::as_it_is(
            l[j],
        )(#[trigger] cs[0][j]) by {
            assert(lists[0][j] == l[j]);
        }
    }
    if one_list_gives(t, x, row, l, cs, g) {
        assert(expansion(q, t, x, row, vs, cs, g));
    }
}

/// What a row expands to of the column that has its list, without that column, it expands to
/// of the list itself.
proof fn lemma_row_dropped(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    s: Stage,
    row: Record,
    v: Value,
    o: Fate<Seq<Record>>,
)
    requires
        covers_applied_list(q, t, x),
        reads_hidden(x, y),
        expand_of(s) == Some(x),
        in_order(row),
        !holds(row, hidden_of(x)),
        super::meaning::value(on_row(q, t, row), list_value(x, 0))(Ok::<Value, Stop>(v)),
        held_row(q, listed_table(q, t, x), y, with(row, hidden_of(x), v), o),
    ensures
        expands(q, t, s, row, super::hidden::dropped_all(all_hidden(x), o)),
{
    hide(expansion);
    hide(rows_expanded);
    let u = listed_table(q, t, x);
    let name = name_of(x.lists@[0].0);
    let h = hidden_of(x);
    let gone = all_hidden(x);
    let urow = with(row, h, v);
    lemma_as_list(name, name);
    reveal_strlit("list::");
    assert(name_of(x.lists@[0].0) == name);
    assert(h != name) by {
        assert(h.len() == name.len() + 6);
    }
    assert(gone =~= seq![h]);
    assert(list_of(y.lists@[0].0) == Some(h));
    lemma_with_in_order(row, h, v);
    lemma_with_map(row, h, v);
    lemma_keys(urow, h);
    assert(column(Value::Map(urow), h) == v) by {
        reveal(column);
    }
    assert(held(y, urow, 0) == v);
    assert(values_held(y, urow) =~= seq![Ok::<Value, Stop>(v)]);
    let cs = choose|cs: Seq<Seq<Fate<Value>>>| #[trigger]
        expansion(q, u, y, urow, values_held(y, urow), cs, o);
    let l = super::meaning::tables::expanded::elements(v, x.as_arrays);
    lemma_one_list(q, u, y, urow, v, cs, o);
    let had = rows_expanded(u, y, urow, cs, 1);
    let want = rows_expanded(t, x, row, cs, 1);
    assert(list_name(u, y.lists@[0].0) == Some(name));
    assert(list_name(t, x.lists@[0].0) == Some(name));
    assert forall|j: int| 0 <= j < l.len() implies #[trigger] want(j)
        == super::hidden::dropped_all(gone, had(j)) by {
        lemma_one_dropped(u, t, x, y, row, v, cs, j);
    }
    lemma_each_dropped(gone, l.len(), had, want);
    let g = super::hidden::dropped_all(gone, o);
    let vs = seq![Ok::<Value, Stop>(v)];
    lemma_one_list(q, t, x, row, v, cs, g);
    lemma_list_value(q, t, x, s, row, Ok(v));
    reveal(names_once);
    lemma_expands(q, t, s, row, vs, cs, g);
}

/// A place whose element is there has its row.
proof fn lemma_cells_there(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
)
    requires
        cs.len() == 1,
        0 <= j < cs[0].len(),
        cs[0][j] is Ok,
    ensures
        rows_expanded(t, x, row, cs, 1)(j) is Ok,
{
    let at = super::meaning::tables::expanded::cells_at(cs, j, 1);
    assert(at =~= seq![cs[0][j]]);
    reveal_with_fuel(opentide_semantics::env::each, 3);
}

/// A row whose list stops the query expands to that stop, and one whose list does not has rows.
proof fn lemma_some_expansion(
    q: Asked,
    t: Tabled,
    x: Expand,
    s: Stage,
    row: Record,
    v: Fate<Value>,
) -> (g: Fate<Seq<Record>>)
    requires
        covers_applied_list(q, t, x),
        expand_of(s) == Some(x),
        super::meaning::value(on_row(q, t, row), list_value(x, 0))(v),
    ensures
        expands(q, t, s, row, g),
        v matches Err(stop) ==> g == Err::<Seq<Record>, Stop>(stop),
        v is Ok ==> g is Ok,
{
    let vs = seq![v];
    lemma_list_value(q, t, x, s, row, v);
    assert(vs[0] == v);
    match v {
        Err(stop) => {
            let cs = seq![Seq::<Fate<Value>>::empty()];
            let g = Err::<Seq<Record>, Stop>(stop);
            assert(expansion(q, t, x, row, vs, cs, g));
            reveal(names_once);
            lemma_expands(q, t, s, row, vs, cs, g);
            g
        },
        Ok(value) => {
            let l = super::meaning::tables::expanded::elements(value, x.as_arrays);
            let cells = Seq::new(l.len(), |j: int| Ok::<Value, Stop>(l[j]));
            let cs = seq![cells];
            let f = rows_expanded(t, x, row, cs, 1);
            assert forall|j: int| 0 <= j < l.len() implies (#[trigger] f(j)) is Ok by {
                lemma_cells_there(t, x, row, cs, j);
            }
            lemma_each_there(l.len(), f);
            let g = each_row(l.len(), f);
            lemma_one_list(q, t, x, row, value, cs, g);
            reveal(names_once);
            lemma_expands(q, t, s, row, vs, cs, g);
            g
        },
    }
}

/// What the expansion of the column allows, the expansion of the list allows, once the column
/// is gone.
proof fn lemma_applied_rows(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    s: Stage,
    f: Fate<Seq<Record>>,
)
    requires
        covers_applied_list(q, t, x),
        reads_hidden(x, y),
        expand_of(s) == Some(x),
        (held_table(q, listed_table(q, t, x), y).may)(f),
    ensures
        then(t.may, expand_rows(q, t, s))(super::hidden::dropped_all(all_hidden(x), f)),
{
    let u = listed_table(q, t, x);
    let gone = all_hidden(x);
    let out = super::hidden::dropped_all(gone, f);
    let name = name_of(x.lists@[0].0);
    let hid = hidden_of(x);
    assert(name_of(x.lists@[0].0) == name);
    let g = choose|g: Fate<Seq<Record>>| #[trigger]
        (u.may)(g) && match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(more) => held_rows(q, u, y)(more)(f),
        };
    let all = |rows: Seq<Record>| row_by_row(rows.len(), listed_at(q, t, x, rows));
    assert(u.may == then(fitting(q, t), all));
    let from = choose|from: Fate<Seq<Record>>| #[trigger]
        fitting(q, t)(from) && match from {
            Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => all(rows)(g),
        };
    assert((t.may)(from));
    if let Ok(rows) = from {
        let one = listed_at(q, t, x, rows);
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(rows.len(), one, pick, g);
        let v_of = |i: int|
            choose|v: Fate<Value>|
                super::meaning::value(on_row(q, t, rows[i]), list_value(x, 0))(v) && pick(i)
                    == #[trigger] with_lists(x, rows[i], seq![v]);
        assert forall|i: int| 0 <= i < rows.len() implies super::meaning::value(
            on_row(q, t, rows[i]),
            list_value(x, 0),
        )(#[trigger] v_of(i)) && match v_of(i) {
            Err(stop) => pick(i) == Err::<Seq<Record>, Stop>(stop),
            Ok(v) => pick(i) == Ok::<Seq<Record>, Stop>(seq![with(rows[i], hid, v)]),
        } by {
            assert(one(i, pick(i)));
            let vs = choose|vs: Seq<Fate<Value>>| #[trigger]
                lists_come(q, t, x, rows[i], vs) && pick(i) == with_lists(x, rows[i], vs);
            assert(vs =~= seq![vs[0]]);
            assert(with_lists(x, rows[i], seq![vs[0]]) == pick(i));
            let v = v_of(i);
            assert(super::meaning::value(on_row(q, t, rows[i]), list_value(x, 0))(v) && pick(i)
                == with_lists(x, rows[i], seq![v]));
            reveal_with_fuel(opentide_semantics::env::each, 3);
            if let Ok(value) = v {
                let cells = super::computed::hidden_cells(x, seq![value]);
                assert(cells =~= seq![(hid, value)]);
                assert(cells.drop_last() =~= Seq::empty());
                reveal_with_fuel(over, 2);
            }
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
                    let o = lemma_some_expansion(q, t, x, s, rows[i], v_of(i));
                    assert(expands(q, t, s, rows[i], o));
                }
                lemma_same_stop(rows.len(), pick, less);
                assert(picks(rows.len(), expand_at(q, t, s, rows), less, out));
                assert(expand_rows(q, t, s)(rows)(out));
            },
            Ok(more) => {
                let held_of = held_at(q, u, y, more);
                let then_ = choose|p: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                    picks(more.len(), held_of, p, f);
                assert forall|i: int| 0 <= i < rows.len() implies ((#[trigger] pick(i)) matches Ok(
                    s,
                ) ==> s.len() == 1) by {
                    let v = v_of(i);
                }
                lemma_came(rows.len(), pick, more);
                lemma_through(gone, rows.len(), pick, more, then_);
                let less = through(gone, pick, then_);
                assert forall|i: int| 0 <= i < rows.len() implies expand_at(q, t, s, rows)(
                    i,
                    #[trigger] less(i),
                ) by {
                    let v = v_of(i);
                    assert(comes_as(pick, more, i));
                    assert(fits_row(q, t, rows[i]));
                    match v {
                        Err(stop) => {
                            let o = lemma_some_expansion(q, t, x, s, rows[i], v);
                            assert(o == less(i));
                        },
                        Ok(value) => {
                            let at = came(pick, i);
                            assert(held_of(at, then_(at)));
                            assert(seq![more[at]][0] == seq![with(rows[i], hid, value)][0]);
                            assert(!holds(rows[i], hid));
                            lemma_row_dropped(q, t, x, y, s, rows[i], value, then_(at));
                        },
                    }
                }
                assert(picks(rows.len(), expand_at(q, t, s, rows), less, out));
                assert(expand_rows(q, t, s)(rows)(out));
            },
        }
    }
    assert(then(t.may, expand_rows(q, t, s))(out));
}

/// What the stage is of a table whose list is covered.
proof fn lemma_applied_is(q: Asked, t: Tabled, x: Expand, s: Stage)
    requires
        covers_applied_list(q, t, x),
        expand_of(s) == Some(x),
    ensures
        well_listed(t, x),
        expanded(q, t, s).may == then(t.may, expand_rows(q, t, s)),
        expanded(q, t, s).columns == set_column(t.columns, name_of(x.lists@[0].0), Type::Dyn),
        expanded(q, t, s).open == t.open,
        expanded(q, t, s).stored == t.stored,
        expanded(q, t, s).given == t.given,
{
    let name = name_of(x.lists@[0].0);
    reveal(names_once);
    assert(list_name(t, x.lists@[0].0) == Some(name));
    assert(well_listed(t, x));
    reveal_with_fuel(listed_columns, 2);
}

/// The last `map` gives what the stage does.
pub(in crate::kql) proof fn lemma_applied_last(
    q: Asked,
    t: Tabled,
    x: Expand,
    y: Expand,
    s: Stage,
    named: Seq<(Text, formal::Json)>,
    gone: Seq<String>,
    j: formal::Json,
    r: formal::Json,
)
    requires
        covers_applied_list(q, t, x),
        reads_hidden(x, y),
        expand_of(s) == Some(x),
        gives(j, named, q, held_table(q, listed_table(q, t, x), y)),
        gone.map_values(|n: String| n@) == all_hidden(x),
        is_node(
            r,
            "map"@,
            seq![("input"@, j), ("set"@, each_pair(Seq::empty())), ("drop"@, each(gone))],
        ),
    ensures
        gives(r, named, q, expanded(q, t, s)),
{
    reveal(gives);
    let u = listed_table(q, t, x);
    let v = held_table(q, u, y);
    let made = expanded(q, t, s);
    let name = name_of(x.lists@[0].0);
    let h = hidden_of(x);
    let cols = all_hidden(x);
    lemma_applied_is(q, t, x, s);
    lemma_as_list(name, name);
    reveal_strlit("list::");
    assert(name_of(x.lists@[0].0) == name);
    assert(cols =~= seq![h]);
    assert(h != name) by {
        assert(h.len() == name.len() + 6);
    }
    reveal_with_fuel(super::computed::hidden_columns, 2);
    reveal_with_fuel(listed_columns, 2);
    assert(u.columns == set_column(t.columns, h, Type::Dyn));
    assert(list_name(u, y.lists@[0].0) == Some(name));
    assert(v.columns == set_column(u.columns, name, Type::Dyn));
    assert forall|rows: Seq<Record>| #[trigger] all_fit(q, v, rows) implies all_fit(
        q,
        made,
        all_without(rows, cols),
    ) by {
        let out = all_without(rows, cols);
        assert forall|i: int| 0 <= i < out.len() implies fits_row(q, made, #[trigger] out[i]) by {
            let row = rows[i];
            assert(fits_row(q, v, row));
            lemma_without(row, cols);
            let less = without(row, cols);
            assert(out[i] == less);
            assert forall|c: Text| #[trigger]
                found(made.columns, c) == Some(Type::Str) && q.names.contains(c) implies as_map(
                less,
            ).contains_key(kept_as(made.stored, c)) && !(one(
                as_map(less)[kept_as(made.stored, c)],
            ) is Missing) by {
                lemma_found_set(t.columns, name, Type::Dyn, c);
                lemma_found_set(t.columns, h, Type::Dyn, c);
                lemma_found_set(u.columns, name, Type::Dyn, c);
                assert(c != name);
                super::beside::lemma_found_has(t.columns, h);
                super::beside::lemma_found_has(made.columns, c);
                assert(c != h);
                assert(found(v.columns, c) == Some(Type::Str));
                let key = kept_as(made.stored, c);
                assert(!cols.contains(key)) by {
                    if key == h {
                        assert(h[0] == 'l');
                        assert(c == key);
                    }
                }
                assert(super::beside::cell(less, key) == super::beside::cell(row, key));
                lemma_keys(row, key);
                lemma_keys(less, key);
            }
        }
    }
    assert forall|w: World, p: means::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(made, at) implies #[trigger] gives_so(
        q,
        made,
        w,
        p,
        at,
    ) by {
        lemma_drops(r, j, gone, p);
        lemma_drop_here(w, p, at, cols);
        let under = *p->Map_input;
        assert(gives_so(q, v, w, under, at.part(0)));
        match table(w, under, at.part(0)) {
            Ok(rows) => {
                lemma_applied_rows(q, t, x, y, s, Ok(bare_rows(rows)));
            },
            Err(stop) => {
                lemma_applied_rows(q, t, x, y, s, Err(stop));
            },
        }
    }
}

/// What the expansion of one plain column promises of its walk: of a table that it is
/// covered for, what it makes, the meaning allows of that expansion.
pub(in crate::kql) open spec fn walks_applied_column(
    k: Kql,
    from: Table,
    to: Table,
    s: Stage,
    x: Expand,
) -> bool {
    forall|q: Asked, t: Tabled|
        #![trigger at_work(k, from, q, t), covers_applied_list(q, t, x)]
        at_work(k, from, q, t) && covers_applied_list(q, t, x) ==> carries(
            k,
            from,
            k,
            to,
            q,
            t,
            expanded(q, t, s),
        )
}

/// The nodes that the lowering makes of it walk so.
pub(in crate::kql) proof fn lemma_applied_column_walk(
    k: Kql,
    from: Table,
    to: Table,
    s: Stage,
    x: Expand,
)
    requires
        expand_of(s) == Some(x),
        from.copies.keeps_none() && from.order@.len() == 0 ==> forall|rows: crate::profile::RowsSay|
         #[trigger]
            is_applied_column(from, to, x, list_of(x.lists@[0].0)->0, rows),
    ensures
        walks_applied_column(k, from, to, s, x),
{
    assert forall|q: Asked, t: Tabled|
        #![trigger at_work(k, from, q, t), covers_applied_list(q, t, x)]
        at_work(k, from, q, t) && covers_applied_list(q, t, x) implies carries(
        k,
        from,
        k,
        to,
        q,
        t,
        expanded(q, t, s),
    ) by {
        let name = list_of(x.lists@[0].0)->0;
        assert(is_applied_column(from, to, x, name, q.rows));
        let (y, set, gone, first, second) = choose|
            y: Expand,
            set: Seq<(String, Term)>,
            gone: Seq<String>,
            first: formal::Json,
            second: formal::Json,
        | #[trigger]
            is_applied_by(from, to, x, y, set, gone, first, second, name, q.rows);
        let u = expanded(q, t, s);
        lemma_applied_is(q, t, x, s);
        assert(y.lists@.len() == 1);
        assert(y.index is None);
        assert(name_of(y.lists@[0].0) == name_of(x.lists@[0].0));
        reveal_with_fuel(super::spread::spread_columns, 2);
        assert(known(to.columns@) == u.columns);
        assert(at_work(k, to, q, u));
        if had_room(k, k) && stands(k, from, q, t) {
            let named = k.s.named();
            lemma_applied_first(q, t, x, set, named, from.plan.formal(), first);
            lemma_applied_second(q, t, x, y, named, first, second);
            lemma_applied_last(q, t, x, y, s, named, gone, second, to.plan.formal());
        }
    }
}

} // verus!
