//! The walk of an `mv-apply` whose pipeline makes its rows anew (#5243): the pipeline's own walk
//! begins with the table of one row, and what the three nodes around it give is what
//! [`super::stands`] says.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::Stop;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, below, column};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::Kql;
use super::super::applied_plan::lemma_expands_alike;
use super::super::applied_rows::lemma_applied_stages;
use super::super::applied_sparse::plain_columns;
use super::super::datatable::all_own;
use super::super::frame::{extends, had_room, known};
use super::super::kept::covers_kept;
use super::super::meaning::tables::expanded::{
    applied, applied_columns, applied_stages, as_named, expanded, is_listed, list_key, list_name,
    names_once, stages_of, sub_table, well_listed,
};
use super::super::meaning::tables::named_apart;
use super::super::meaning::tables::rows::has_column;
use super::super::meaning::tables::shapes::set_columns;
use super::super::meaning::{Asked, Tabled, found};
use super::super::sorted::order_is_read;
use super::super::spread::are_plain_lists;
use super::super::staged::{
    after_stage, after_stages, all_fit, at_work, carries, covers_applied_anew, covers_expansion,
    covers_stage, covers_stages, fits_row, gives, lemma_beside_on, lemma_carries_on,
    lemma_more_named, may_name, moves_on, sees, stands, walks_stage, walks_stages, works,
};
use super::super::tree::{Does, Expand, Name, Stage};
use super::super::types::{Table, Type};
use super::super::unnamed_stages::shapes_alike;
use super::base::{
    lemma_found_once, lemma_one_alike, lemma_one_stands, names_in, one_of, part_of, passes,
    passes_cells,
};
use super::covered::{
    covers_apart, covers_one, expansion, is_asked, is_passed, kinds_anew, passed_of, walks_anew,
};
use super::listed::{lemma_plain_lists, listed_names, plain_lists, title, titles};
use super::parted::lemma_shapes_after;
use super::plan::passes_on;
use super::read::{holds_each, lemma_nodes_read, sends_each};
use super::returned::{covers_anew, ends_as, goes_first, hides_well, lemma_one_shape};
use super::stands::{apart, lemma_stands_anew, may_be_row, runs_inside, texts_of};
use super::{hides, param_of};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::{each_row, is_node};
use crate::made::{each, each_pair, says_plan};
use crate::pattern::views;
use crate::words::JoinKind;

verus! {

// ------------------------------------------------------------------ what is passed on
/// Parameters that pass the row without any column on.
pub(in crate::kql) open spec fn none_passed(cols: Seq<(String, Type)>) -> Map<Text, Value> {
    Map::new(
        cols.map_values(|c: (String, Type)| param_of(c.0@)).to_set(),
        |name: Text| Value::Missing,
    )
}

/// They do so.
proof fn lemma_none_passed(cols: Seq<(String, Type)>)
    ensures
        passes(none_passed(cols), cols, Seq::empty()),
{
    let names = cols.map_values(|c: (String, Type)| param_of(c.0@));
    let none: Record = Seq::empty();
    assert forall|c: int| 0 <= c < cols.len() implies none_passed(cols).contains_key(
        param_of((#[trigger] cols[c]).0@),
    ) && none_passed(cols)[param_of(cols[c].0@)] == column(Value::Map(none), cols[c].0@) by {
        lemma_nothing(cols[c].0@);
        assert(names[c] == param_of(cols[c].0@));
        assert(names.to_set().contains(names[c]));
    }
}

/// Each column that is passed on is one of the table's.
proof fn lemma_passed_within(columns: Seq<(Text, Type)>, names: Seq<Name>, c: int)
    requires
        0 <= c < passed_of(columns, names).len(),
    ensures
        columns.contains(passed_of(columns, names)[c]),
    decreases columns.len(),
{
    reveal(Seq::filter);
    if columns.len() > 0 {
        let rest = columns.drop_last();
        let some = passed_of(rest, names);
        if c < some.len() {
            lemma_passed_within(rest, names, c);
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == some[c];
            assert(columns[i] == passed_of(columns, names)[c]);
        } else {
            assert(columns[columns.len() - 1] == passed_of(columns, names)[c]);
        }
    }
}

/// The columns that are passed on are the table's, each once.
proof fn lemma_passed_columns(t: Tabled, cols: Seq<(String, Type)>, names: Seq<Name>)
    requires
        apart(t.columns),
        known(cols) == passed_of(t.columns, names),
    ensures
        forall|c: int|
            0 <= c < cols.len() ==> found(t.columns, (#[trigger] cols[c]).0@) == Some(cols[c].1),
        forall|c: int|
            0 <= c < cols.len() ==> exists|i: int|
                0 <= i < t.columns.len() && #[trigger] t.columns[i] == (
                    (#[trigger] cols[c]).0@,
                    cols[c].1,
                ),
{
    assert forall|c: int| 0 <= c < cols.len() implies found(t.columns, (#[trigger] cols[c]).0@)
        == Some(cols[c].1) && exists|i: int|
        0 <= i < t.columns.len() && #[trigger] t.columns[i] == (cols[c].0@, cols[c].1) by {
        let some = known(cols);
        assert(some[c] == (cols[c].0@, cols[c].1));
        lemma_passed_within(t.columns, names, c);
        let i = choose|i: int| 0 <= i < t.columns.len() && t.columns[i] == some[c];
        lemma_found_once(t.columns, i);
    }
}

/// The table of one row is one that the walk of the pipeline may begin with.
proof fn lemma_one_at_work(
    k: Kql,
    from: Table,
    one: Table,
    q: Asked,
    t: Tabled,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        at_work(k, from, q, t),
        !from.open,
        is_first(one, cols),
    ensures
        at_work(k, one, q, one_of(t, cols, row, params)),
{
}

/// Whether a table is the one that the pipeline begins with, but for its plan.
pub(in crate::kql) open spec fn is_first(one: Table, cols: Seq<(String, Type)>) -> bool {
    &&& one.columns@ == cols
    &&& !one.open
    &&& one.copies.keeps_none()
    &&& one.order@.len() == 0
    &&& one.split@.len() == 0
}

/// Whether its plan gives the one row.
pub(in crate::kql) open spec fn is_one(
    plan: formal::Json,
    cols: Seq<(String, Type)>,
    names: Seq<String>,
    cells: Vec<Term>,
) -> bool {
    &&& is_node(plan, "values"@, seq![("columns"@, each(names)), ("rows"@, each_row(seq![cells]))])
    &&& names.len() == cols.len()
    &&& forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i])@ == cols[i].0@
    &&& passes_cells(cells@, cols)
}

// ------------------------------------------------------------------ the pipeline over one row
/// What the walks of the lists and of the stages say of the table of one row.
#[verifier::spinoff_prover]
proof fn lemma_one_walked(
    ordered: bool,
    k: Kql,
    one: Table,
    k1: Kql,
    mid: Table,
    k2: Kql,
    made: Table,
    s: Stage,
    q: Asked,
    w: World,
    t: Tabled,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        at_work(k, one, q, one_of(t, cols, row, params)),
        sees(q, w),
        ordered == order_is_read(q.names),
        covers_applied_anew(q, t, s),
        is_passed(q, t, s, cols, row, params),
        walks_stage(k, one, k1, mid, expansion(s)),
        s.is matches Does::Apply(_, of, _) && walks_stages(ordered, k1, mid, k2, made, of@),
        k2.s.large().len() >= k1.s.large().len(),
    ensures
        covers_one(q, t, s, cols, row, params),
        carries(
            k,
            one,
            k2,
            made,
            q,
            one_of(t, cols, row, params),
            ends_as(q, t, s, expansion(s), cols, row, params),
        ),
{
    hide(at_work);
    hide(covers_anew);
    hide(covers_expansion);
    hide(after_stages);
    hide(expanded);
    let ex = expansion(s);
    let first = one_of(t, cols, row, params);
    if let Does::Apply(x, of, _) = s.is {
        let u = expanded(q, first, ex);
        let was = after_stages(q, u, of@, of@.len());
        assert(covers_one(q, t, s, cols, row, params));
        assert(covers_stage(q, first, ex)) by {
            reveal_with_fuel(covers_stage, 1);
        }
        assert(after_stage(q, first, ex) == u) by {
            reveal(covers_anew);
            assert(names_once(first.columns, x));
            lemma_expands_alike(q, first, x, s, ex);
        }
        assert(carries(k, one, k1, mid, q, first, u));
        assert(covers_stages(q, u, of@, of@.len())) by {
            reveal_with_fuel(covers_applied_anew, 1);
            assert forall|i: int| 0 <= i < of@.len() implies covers_stage(
                q,
                after_stages(q, u, of@, i as nat),
                #[trigger] of@[i],
            ) by {
                assert(is_passed(q, t, s, cols, row, params));
            }
        }
        if k1.s.large().len() == k.s.large().len() {
            assert(works(k1, mid, q, u));
            assert(carries(k1, mid, k2, made, q, u, was));
            assert(u.beside == first.beside) by {
                reveal(expanded);
            }
            if k2.s.large().len() == k1.s.large().len() {
                lemma_carries_on(k, one, k1, mid, k2, made, q, first, u, was);
            }
        }
    }
}

// ------------------------------------------------------------------ the table after it
/// Whether a table is the one that goes on, but for its plan.
pub(in crate::kql) open spec fn is_left(
    from: Table,
    made: Table,
    to: Table,
    x: Expand,
    gone: Seq<String>,
) -> bool {
    &&& known(to.columns@) == set_columns(
        known(from.columns@).filter(
            |c: (Text, Type)| !titles(x).contains(c.0) || has_column(known(made.columns@), c.0),
        ),
        known(made.columns@),
        made.columns@.len(),
    )
    &&& !to.open
    &&& to.copies.keeps_none()
    &&& to.order@.len() == 0
    &&& to.split@.len() == 0
    &&& forall|name: Text| #[trigger]
        views(gone).contains(name) <==> titles(x).contains(name) || has_column(
            known(made.columns@),
            name,
        )
}

/// Whether the three nodes are around the pipeline's plan.
pub(in crate::kql) open spec fn is_around(
    from: formal::Json,
    second: formal::Json,
    third: formal::Json,
    to: formal::Json,
    inner: formal::Json,
    cols: Seq<(String, Type)>,
    set: Seq<(String, Term)>,
    params: Seq<(String, Term)>,
    gone: Seq<String>,
    after: Seq<String>,
) -> bool {
    &&& is_node(
        second,
        "map"@,
        seq![("input"@, from), ("set"@, each_pair(set)), ("drop"@, each(gone))],
    )
    &&& is_node(
        third,
        "apply"@,
        seq![
            ("input"@, second),
            ("params"@, each_pair(params)),
            ("plan"@, inner),
            ("kind"@, JoinKind::Inner.formal()),
        ],
    )
    &&& is_node(
        to,
        "map"@,
        seq![("input"@, third), ("set"@, each_pair(Seq::empty())), ("drop"@, each(after))],
    )
    &&& holds_each(set, cols)
    &&& sends_each(params, cols)
    &&& after.len() == cols.len()
    &&& forall|c: int| 0 <= c < after.len() ==> (#[trigger] after[c])@ == hides(cols[c].0@)
}

/// A list's name is that of its column, and none goes but those and what the pipeline gives.
proof fn lemma_goes_first(
    t: Tabled,
    x: Expand,
    one: Tabled,
    n: ISet<Text>,
    sub: Tabled,
    gone: Seq<Text>,
)
    requires
        plain_lists(one, x, n),
        shapes_alike(one, t, n),
        t.stored == Map::<Text, Text>::empty(),
        forall|name: Text| #[trigger]
            gone.contains(name) <==> titles(x).contains(name) || has_column(sub.columns, name),
    ensures
        goes_first(t, x, sub, gone),
        well_listed(t, x),
        names_once(t.columns, x),
        forall|name: Text| #[trigger] is_listed(t, x, name) == titles(x).contains(name),
{
    lemma_plain_lists(one, t, x, n);
    assert forall|k: int| 0 <= k < x.lists@.len() implies list_name(t, (#[trigger] x.lists@[k]).0)
        == Some(titles(x)[k]) by {
        assert(super::super::unnamed_stages::plain_item(x.lists@[k].0, n));
        super::listed::lemma_title(t, x, n, k);
    }
    assert forall|name: Text| #[trigger] list_key(t, x)(name) == titles(x).contains(name) by {
        if titles(x).contains(name) {
            let k = choose|k: int| 0 <= k < titles(x).len() && titles(x)[k] == name;
            assert(list_name(t, x.lists@[k].0) == Some(name));
        }
        if list_key(t, x)(name) {
            let k = choose|k: int|
                0 <= k < x.lists@.len() && list_name(t, (#[trigger] x.lists@[k]).0) == Some(name);
            assert(titles(x)[k] == name);
        }
    }
    assert forall|name: Text| #[trigger] is_listed(t, x, name) == titles(x).contains(name) by {
        if titles(x).contains(name) {
            let k = choose|k: int| 0 <= k < titles(x).len() && titles(x)[k] == name;
            assert(list_name(t, x.lists@[k].0) == Some(name));
        }
        if is_listed(t, x, name) {
            let k = choose|k: int|
                0 <= k < x.lists@.len() && list_name(t, (#[trigger] x.lists@[k]).0) == Some(name);
            assert(titles(x)[k] == name);
        }
    }
}

/// The columns that go on are those that KQL has, whatever the pipeline gives.
#[verifier::spinoff_prover]
proof fn lemma_columns_left(
    t: Tabled,
    x: Expand,
    from: Table,
    made: Table,
    to: Table,
    sub: Tabled,
    gone: Seq<String>,
)
    requires
        t.columns == known(from.columns@),
        sub.columns == known(made.columns@),
        is_left(from, made, to, x, gone),
        forall|name: Text| #[trigger] is_listed(t, x, name) == titles(x).contains(name),
    ensures
        applied_columns(t, x, sub) == known(to.columns@),
{
    let a = |c: (Text, Type)| !is_listed(t, x, c.0) || has_column(sub.columns, c.0);
    let b = |c: (Text, Type)| !titles(x).contains(c.0) || has_column(known(made.columns@), c.0);
    assert(a =~= b);
    assert(made.columns@.len() == known(made.columns@).len());
}

/// The table of an `mv-apply` whose lists have names.
proof fn lemma_applied_is(q: Asked, t: Tabled, s: Stage, x: Expand)
    requires
        !t.open,
        s.is matches Does::Apply(y, _, _) && y == x && well_listed(t, x) && names_once(
            t.columns,
            x,
        ),
    ensures
        applied(q, t, s).stored == t.stored,
        applied(q, t, s).given == t.given,
        applied(q, t, s).beside == t.beside,
        applied(q, t, s).open == applied_stages(
            q,
            sub_table(t, x, Seq::empty()),
            s,
            stages_of(s),
        ).open,
        applied(q, t, s).columns == applied_columns(
            t,
            x,
            applied_stages(q, sub_table(t, x, Seq::empty()), s, stages_of(s)),
        ),
{
    reveal_with_fuel(applied, 1);
}

/// What is asked of one row, of a table that is covered.
#[verifier::spinoff_prover]
proof fn lemma_one_of_all(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        covers_apart(q, t, s),
        is_passed(q, t, s, cols, row, params),
    ensures
        covers_one(q, t, s, cols, row, params),
        t.beside is None,
        t.stored == Map::<Text, Text>::empty(),
        !t.open,
{
    hide(covers_one);
    hide(is_passed);
}

/// The names that are passed on are each another.
proof fn lemma_cols_apart(cols: Seq<(String, Type)>)
    requires
        named_apart(cols),
    ensures
        texts_of(cols).no_duplicates(),
{
    assert forall|i: int, j: int| 0 <= i < j < cols.len() implies texts_of(cols)[i] != texts_of(
        cols,
    )[j] by {
        assert(cols[i].0@ != cols[j].0@);
    }
}

/// Of it, what the columns are.
#[verifier::spinoff_prover]
proof fn lemma_of_one(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        covers_one(q, t, s, cols, row, params),
    ensures
        ({
            let was = ends_as(q, t, s, expansion(s), cols, row, params);
            &&& !was.open && plain_columns(was.columns) && apart(was.columns)
            &&& s.is matches Does::Apply(x, _, _) && plain_lists(
                one_of(t, cols, row, params),
                x,
                names_in(cols),
            )
        }),
        named_apart(cols),
{
    hide(ends_as);
    hide(plain_lists);
    hide(named_apart);
    hide(well_listed);
}

/// What is asked of the one row, as the lemmas below need it.
#[verifier::spinoff_prover]
proof fn lemma_one_asked(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        covers_apart(q, t, s),
        is_passed(q, t, s, cols, row, params),
    ensures
        ({
            let was = ends_as(q, t, s, expansion(s), cols, row, params);
            &&& covers_one(q, t, s, cols, row, params)
            &&& !was.open && plain_columns(was.columns) && apart(was.columns)
            &&& s.is matches Does::Apply(x, _, _) && plain_lists(
                one_of(t, cols, row, params),
                x,
                names_in(cols),
            )
        }),
        t.beside is None,
        t.stored == Map::<Text, Text>::empty(),
        !t.open,
        texts_of(cols).no_duplicates(),
{
    hide(ends_as);
    hide(plain_lists);
    hide(named_apart);
    hide(covers_one);
    hide(covers_apart);
    hide(is_passed);
    lemma_one_of_all(q, t, s, cols, row, params);
    lemma_of_one(q, t, s, cols, row, params);
    lemma_cols_apart(cols);
    assert(covers_one(q, t, s, cols, row, params));
}

/// What the table is that goes on.
#[verifier::spinoff_prover]
proof fn lemma_left_columns(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    from: Table,
    made: Table,
    to: Table,
    gone: Seq<String>,
)
    requires
        covers_apart(q, t, s),
        is_passed(q, t, s, cols, Seq::empty(), none_passed(cols)),
        t.columns == known(from.columns@),
        ends_as(q, t, s, expansion(s), cols, Seq::empty(), none_passed(cols)).columns == known(
            made.columns@,
        ),
        s.is matches Does::Apply(x, _, _) && is_left(from, made, to, x, gone),
    ensures
        applied(q, t, s).columns == known(to.columns@),
        applied(q, t, s).stored == t.stored,
        applied(q, t, s).given == t.given,
        applied(q, t, s).beside == t.beside,
        !applied(q, t, s).open,
        s.is matches Does::Apply(x, _, _) && well_listed(t, x) && forall|sub: Tabled| #[trigger]
            applied_columns(t, x, sub) == applied(q, t, s).columns || sub.columns != known(
                made.columns@,
            ),
        s.is matches Does::Apply(x, _, _) && forall|sub: Tabled|
            sub.columns == known(made.columns@) ==> #[trigger] goes_first(t, x, sub, views(gone)),
{
    let none: Record = Seq::empty();
    let ex = expansion(s);
    let pass = none_passed(cols);
    if let Does::Apply(x, of, asked) = s.is {
        let one = one_of(t, cols, none, pass);
        let n = names_in(cols);
        let names = views(gone);
        lemma_one_asked(q, t, s, cols, none, pass);
        assert(shapes_alike(one, t, n)) by {
            reveal(covers_apart);
            reveal(covers_one);
            lemma_passed_columns(t, cols, x.asked->0@);
            lemma_one_alike(t, cols, none, pass);
        }
        assert(covers_anew(q, t, s, ex, cols, none, pass)) by {
            reveal(covers_one);
        }
        lemma_one_shape(q, t, s, ex, cols, none, pass, Seq::empty());
        let shape = applied_stages(q, sub_table(t, x, Seq::empty()), s, stages_of(s));
        lemma_shape_closed(q, t, s, cols, none, pass);
        assert(forall|name: Text| #[trigger]
            names.contains(name) <==> titles(x).contains(name) || has_column(
                known(made.columns@),
                name,
            )) by {
            reveal(is_left);
        }
        assert forall|sub: Tabled|
            sub.columns == known(made.columns@) implies #[trigger] goes_first(t, x, sub, names) by {
            lemma_goes_first(t, x, one, n, sub, names);
        }
        lemma_goes_first(t, x, one, n, shape, names);
        assert forall|sub: Tabled|
            sub.columns == known(made.columns@) implies #[trigger] applied_columns(t, x, sub)
            == known(to.columns@) by {
            lemma_columns_left(t, x, from, made, to, sub, gone);
        }
        lemma_applied_is(q, t, s, x);
    }
}

/// The pipeline over what a row expands to is no table that may have other columns.
#[verifier::spinoff_prover]
proof fn lemma_shape_closed(
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        covers_one(q, t, s, cols, row, params),
        shapes_alike(one_of(t, cols, row, params), t, names_in(cols)),
    ensures
        s.is matches Does::Apply(x, _, _) && !applied_stages(
            q,
            sub_table(t, x, Seq::empty()),
            s,
            stages_of(s),
        ).open,
{
    hide(after_stages);
    hide(applied_stages);
    hide(super::super::unnamed_stages::plain_stage);
    let ex = expansion(s);
    if let Does::Apply(x, of, _) = s.is {
        let one = one_of(t, cols, row, params);
        let n = names_in(cols);
        let a = expanded(q, one, ex);
        let b = sub_table(t, x, Seq::empty());
        lemma_plain_lists(one, t, x, n);
        super::listed::lemma_columns_pair(one, t, x, n);
        assert(shapes_alike(a, b, listed_names(x, n)));
        lemma_applied_stages(q, b, s, of@.len());
        lemma_shapes_after(q, a, b, of@, of@.len(), listed_names(x, n));
    }
}

// ------------------------------------------------------------------ the whole
/// What the pipeline's plan gives, whichever row it runs for.
#[verifier::spinoff_prover]
proof fn lemma_runs_inside(
    ordered: bool,
    k: Kql,
    from: Table,
    one: Table,
    k1: Kql,
    mid: Table,
    k2: Kql,
    made: Table,
    s: Stage,
    q: Asked,
    w: World,
    t: Tabled,
    cols: Seq<(String, Type)>,
    written: Seq<String>,
    cells: Vec<Term>,
    gone: Seq<Text>,
)
    requires
        at_work(k, from, q, t),
        sees(q, w),
        ordered == order_is_read(q.names),
        covers_applied_anew(q, t, s),
        !from.open,
        is_first(one, cols),
        is_one(one.plan.formal(), cols, written, cells),
        s.is matches Does::Apply(x, _, _) && x.asked matches Some(asked) && known(cols)
            == passed_of(t.columns, asked@),
        walks_stage(k, one, k1, mid, expansion(s)),
        s.is matches Does::Apply(_, of, _) && walks_stages(ordered, k1, mid, k2, made, of@),
        k2.s.large().len() >= k1.s.large().len(),
        k2.s.large().len() == k.s.large().len(),
        k2.work < super::super::MOST_WORK,
        k2.s.named() == k.s.named(),
        s.is matches Does::Apply(x, _, _) && forall|sub: Tabled|
            sub.columns == known(made.columns@) ==> #[trigger] goes_first(t, x, sub, gone),
    ensures
        runs_inside(
            made.plan.formal(),
            k.s.named(),
            q,
            t,
            s,
            expansion(s),
            cols,
            gone,
            known(made.columns@),
        ),
{
    hide(at_work);
    hide(after_stages);
    hide(expanded);
    hide(walks_stage);
    hide(walks_stages);
    hide(covers_applied_anew);
    hide(goes_first);
    let ex = expansion(s);
    let shape = known(made.columns@);
    assert forall|row: Record, params: Map<Text, Value>|
        #![trigger ends_as(q, t, s, ex, cols, row, params)]
        may_be_row(q, t, row) && passes(params, cols, row) implies {
        let was = ends_as(q, t, s, ex, cols, row, params);
        &&& covers_anew(q, t, s, ex, cols, row, params)
        &&& gives(made.plan.formal(), k.s.named(), q, was)
        &&& was.columns == shape
        &&& was.stored == Map::<Text, Text>::empty()
        &&& !was.open
        &&& was.beside is Some ==> was.beside == Some(params)
        &&& s.is matches Does::Apply(x, _, _) && goes_first(t, x, was, gone) && hides_well(
            t,
            x,
            was,
            texts_of(cols),
            row,
        )
        &&& !super::super::meaning::tables::expanded::expands(q, t, s, row, Err(Stop::Row))
    } by {
        assert(is_passed(q, t, s, cols, row, params));
        let first = one_of(t, cols, row, params);
        let was = ends_as(q, t, s, ex, cols, row, params);
        assert(at_work(k, one, q, first)) by {
            reveal(at_work);
            lemma_one_at_work(k, from, one, q, t, cols, row, params);
        }
        lemma_one_walked(ordered, k, one, k1, mid, k2, made, s, q, w, t, cols, row, params);
        assert(stands(k, one, q, first)) by {
            reveal(covers_applied_anew);
            lemma_first_stands(k, one, q, t, s, cols, written, cells, row, params);
        }
        assert(works(k2, made, q, was));
        assert(at_work(k2, made, q, was));
        assert(was.columns == shape && was.stored == Map::<Text, Text>::empty()) by {
            reveal(at_work);
        }
        assert(had_room(k, k2) && may_name(k, k2, first));
        assert(stands(k2, made, q, was));
        if let Does::Apply(x, of, _) = s.is {
            lemma_beside_on(q, expanded(q, first, ex), of@, of@.len());
            assert(expanded(q, first, ex).beside == first.beside) by {
                reveal(expanded);
            }
        }
    }
}

/// The plan of the one row gives its table.
#[verifier::spinoff_prover]
proof fn lemma_first_stands(
    k: Kql,
    one: Table,
    q: Asked,
    t: Tabled,
    s: Stage,
    cols: Seq<(String, Type)>,
    written: Seq<String>,
    cells: Vec<Term>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        covers_apart(q, t, s),
        is_passed(q, t, s, cols, row, params),
        may_be_row(q, t, row),
        is_one(one.plan.formal(), cols, written, cells),
    ensures
        stands(k, one, q, one_of(t, cols, row, params)),
{
    hide(ends_as);
    if let Does::Apply(x, _, _) = s.is {
        let asked = x.asked->0@;
        lemma_passed_columns(t, cols, asked);
        assert(covers_one(q, t, s, cols, row, params));
        assert(named_apart(cols));
        assert forall|c: int| 0 <= c < cols.len() implies doubled((#[trigger] cols[c]).0@)
            == cols[c].0@ && q.names.contains(cols[c].0@) by {
            let i = choose|i: int|
                0 <= i < t.columns.len() && #[trigger] t.columns[i] == (cols[c].0@, cols[c].1);
            assert(t.columns[i].0 == cols[c].0@);
        }
        assert(all_own(cols));
        assert(fits_row(q, t, row)) by {
            let (rows, i) = choose|rows: Seq<Record>, i: int|
                0 <= i < rows.len() && #[trigger] rows[i] == row && (t.may)(
                    Ok::<Seq<Record>, Stop>(rows),
                ) && all_fit(q, t, rows);
            assert(fits_row(q, t, rows[i]));
        }
        lemma_one_stands(one.plan.formal(), written, cols, cells, k.s.named(), q, t, row, params);
    }
}

/// What such an `mv-apply` is made of, and how its walk went.
pub(in crate::kql) open spec fn walked_around(
    ordered: bool,
    k: Kql,
    from: Table,
    one: Table,
    k1: Kql,
    mid: Table,
    k2: Kql,
    made: Table,
    to: Table,
    s: Stage,
    cols: Seq<(String, Type)>,
    written: Seq<String>,
    cells: Vec<Term>,
    set: Seq<(String, Term)>,
    params: Seq<(String, Term)>,
    gone: Seq<String>,
    after: Seq<String>,
    second: formal::Json,
    third: formal::Json,
) -> bool {
    &&& !from.open
    &&& is_first(one, cols)
    &&& is_one(one.plan.formal(), cols, written, cells)
    &&& s.is matches Does::Apply(x, _, _) && x.asked matches Some(asked) && known(cols)
        == passed_of(known(from.columns@), asked@) && is_left(from, made, to, x, gone)
    &&& walks_stage(k, one, k1, mid, expansion(s))
    &&& s.is matches Does::Apply(_, of, _) && walks_stages(ordered, k1, mid, k2, made, of@)
    &&& k2.s.large().len() >= k1.s.large().len()
    &&& k2.s.named().len() == k.s.named().len()
    &&& is_around(
        from.plan.formal(),
        second,
        third,
        to.plan.formal(),
        made.plan.formal(),
        cols,
        set,
        params,
        gone,
        after,
    )
}

/// Where a walk is over what such an `mv-apply` is made of, its promise holds.
#[verifier::spinoff_prover]
proof fn lemma_one_query(
    ordered: bool,
    k: Kql,
    from: Table,
    one: Table,
    k1: Kql,
    mid: Table,
    k2: Kql,
    made: Table,
    to: Table,
    s: Stage,
    cols: Seq<(String, Type)>,
    written: Seq<String>,
    cells: Vec<Term>,
    set: Seq<(String, Term)>,
    params: Seq<(String, Term)>,
    gone: Seq<String>,
    after: Seq<String>,
    second: formal::Json,
    third: formal::Json,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        at_work(k, from, q, t),
        sees(q, w),
        ordered == order_is_read(q.names),
        covers_applied_anew(q, t, s),
        walked_around(
            ordered,
            k,
            from,
            one,
            k1,
            mid,
            k2,
            made,
            to,
            s,
            cols,
            written,
            cells,
            set,
            params,
            gone,
            after,
            second,
            third,
        ),
    ensures
        carries(k, from, k2, to, q, t, applied(q, t, s)),
{
    let none: Record = Seq::empty();
    let pass = none_passed(cols);
    let u = applied(q, t, s);
    let names = views(gone);
    assert(t.columns == known(from.columns@)) by {
        reveal(at_work);
    }
    assert(covers_apart(q, t, s)) by {
        reveal_with_fuel(covers_applied_anew, 1);
    }
    lemma_none_passed(cols);
    assert(is_passed(q, t, s, cols, none, pass)) by {
        reveal(is_passed);
    }
    assert(at_work(k, one, q, one_of(t, cols, none, pass))) by {
        reveal(at_work);
        lemma_one_at_work(k, from, one, q, t, cols, none, pass);
    }
    lemma_one_walked(ordered, k, one, k1, mid, k2, made, s, q, w, t, cols, none, pass);
    if k2.s.large().len() == k.s.large().len() {
        assert(k2.s.named() =~= k.s.named());
        if k2.work < super::super::MOST_WORK {
            let was = ends_as(q, t, s, expansion(s), cols, none, pass);
            assert(at_work(k2, made, q, was));
            assert(was.columns == known(made.columns@)) by {
                reveal(at_work);
            }
            lemma_left_columns(q, t, s, cols, from, made, to, gone);
            assert(at_work(k2, to, q, u)) by {
                lemma_left_at_work(k, from, k2, made, to, s, q, t, u, was, gone);
            }
            if stands(k, from, q, t) {
                lemma_runs_inside(
                    ordered,
                    k,
                    from,
                    one,
                    k1,
                    mid,
                    k2,
                    made,
                    s,
                    q,
                    w,
                    t,
                    cols,
                    written,
                    cells,
                    names,
                );
                lemma_to_stands(
                    k,
                    from,
                    made,
                    to,
                    s,
                    q,
                    t,
                    cols,
                    set,
                    params,
                    gone,
                    after,
                    second,
                    third,
                );
            }
        }
    }
}

/// A row without any column has nothing under a name.
proof fn lemma_nothing(name: Text)
    ensures
        column(Value::Map(Seq::<(Text, Value)>::empty()), name) == Value::Missing,
{
    lemma_below_nothing(name, name.len());
    reveal(column);
}

proof fn lemma_below_nothing(name: Text, most: nat)
    ensures
        below(Value::Map(Seq::<(Text, Value)>::empty()), name, most) == Value::Missing,
    decreases most,
{
    if !(most <= 1 || most > name.len()) {
        lemma_below_nothing(name, (most - 1) as nat);
    }
}

/// The table that goes on is one that the walk may go on with.
proof fn lemma_left_at_work(
    k: Kql,
    from: Table,
    k2: Kql,
    made: Table,
    to: Table,
    s: Stage,
    q: Asked,
    t: Tabled,
    u: Tabled,
    was: Tabled,
    gone: Seq<String>,
)
    requires
        at_work(k, from, q, t),
        at_work(k2, made, q, was),
        s.is matches Does::Apply(x, _, _) && is_left(from, made, to, x, gone),
        u.columns == known(to.columns@),
        !u.open,
        u.stored == t.stored,
        u.given == t.given,
        k2.s.named() == k.s.named(),
        k2.given@ == k.given@,
    ensures
        at_work(k2, to, q, u),
{
}

/// The three nodes, read.
proof fn lemma_around_read(
    from: formal::Json,
    second: formal::Json,
    third: formal::Json,
    to: formal::Json,
    inner: formal::Json,
    cols: Seq<(String, Type)>,
    set: Seq<(String, Term)>,
    params: Seq<(String, Term)>,
    gone: Seq<String>,
    after: Seq<String>,
)
    requires
        is_around(from, second, third, to, inner, cols, set, params, gone, after),
    ensures
        forall|p: means_as::Plan| #[trigger]
            says_plan(to, p) ==> exists|a: means_as::Plan, b: means_as::Plan| #[trigger]
                passes_on(p, a, b, texts_of(cols), views(gone)) && says_plan(from, a) && says_plan(
                    inner,
                    b,
                ),
{
    lemma_nodes_read(from, second, third, to, inner, cols, set, params, gone, after);
}

/// What the three nodes give.
#[verifier::spinoff_prover]
proof fn lemma_to_stands(
    k: Kql,
    from: Table,
    made: Table,
    to: Table,
    s: Stage,
    q: Asked,
    t: Tabled,
    cols: Seq<(String, Type)>,
    set: Seq<(String, Term)>,
    params: Seq<(String, Term)>,
    gone: Seq<String>,
    after: Seq<String>,
    second: formal::Json,
    third: formal::Json,
)
    requires
        stands(k, from, q, t),
        covers_apart(q, t, s),
        is_passed(q, t, s, cols, Seq::empty(), none_passed(cols)),
        ends_as(q, t, s, expansion(s), cols, Seq::empty(), none_passed(cols)).columns == known(
            made.columns@,
        ),
        s.is matches Does::Apply(x, _, _) && well_listed(t, x) && forall|sub: Tabled| #[trigger]
            applied_columns(t, x, sub) == applied(q, t, s).columns || sub.columns != known(
                made.columns@,
            ),
        runs_inside(
            made.plan.formal(),
            k.s.named(),
            q,
            t,
            s,
            expansion(s),
            cols,
            views(gone),
            known(made.columns@),
        ),
        is_around(
            from.plan.formal(),
            second,
            third,
            to.plan.formal(),
            made.plan.formal(),
            cols,
            set,
            params,
            gone,
            after,
        ),
    ensures
        gives(to.plan.formal(), k.s.named(), q, applied(q, t, s)),
{
    hide(runs_inside);
    hide(applied);
    hide(ends_as);
    hide(well_listed);
    hide(applied_columns);
    hide(covers_apart);
    hide(covers_one);
    hide(is_passed);
    hide(plain_lists);
    hide(is_around);
    let names = views(gone);
    lemma_one_asked(q, t, s, cols, Seq::empty(), none_passed(cols));
    assert(gives(from.plan.formal(), k.s.named(), q, t));
    lemma_around_read(
        from.plan.formal(),
        second,
        third,
        to.plan.formal(),
        made.plan.formal(),
        cols,
        set,
        params,
        gone,
        after,
    );
    lemma_stands_anew(
        from.plan.formal(),
        to.plan.formal(),
        made.plan.formal(),
        k.s.named(),
        q,
        t,
        s,
        expansion(s),
        cols,
        names,
        known(made.columns@),
    );
}

/// The walk of such an `mv-apply` keeps its promise.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_anew_walked(
    ordered: bool,
    k: Kql,
    from: Table,
    one: Table,
    k1: Kql,
    mid: Table,
    k2: Kql,
    made: Table,
    to: Table,
    s: Stage,
    cols: Seq<(String, Type)>,
    written: Seq<String>,
    cells: Vec<Term>,
    set: Seq<(String, Term)>,
    params: Seq<(String, Term)>,
    gone: Seq<String>,
    after: Seq<String>,
    second: formal::Json,
    third: formal::Json,
)
    requires
        walked_around(
            ordered,
            k,
            from,
            one,
            k1,
            mid,
            k2,
            made,
            to,
            s,
            cols,
            written,
            cells,
            set,
            params,
            gone,
            after,
            second,
            third,
        ),
    ensures
        walks_anew(ordered, k, from, k2, Ok(to), s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_applied_anew(q, t, s) && ordered
            == order_is_read(q.names) implies carries(k, from, k2, to, q, t, applied(q, t, s)) by {
        lemma_one_query(
            ordered,
            k,
            from,
            one,
            k1,
            mid,
            k2,
            made,
            to,
            s,
            cols,
            written,
            cells,
            set,
            params,
            gone,
            after,
            second,
            third,
            q,
            w,
            t,
        );
    }
}

/// A walk that says that the query is too large promises nothing more.
pub(in crate::kql) proof fn lemma_anew_marked(
    ordered: bool,
    k: Kql,
    from: Table,
    one: Table,
    k1: Kql,
    mid: Table,
    last: Kql,
    to: Table,
    s: Stage,
    cols: Seq<(String, Type)>,
)
    requires
        !from.open,
        is_first(one, cols),
        s.is matches Does::Apply(x, _, _) && x.asked matches Some(asked) && known(cols)
            == passed_of(known(from.columns@), asked@),
        walks_stage(k, one, k1, mid, expansion(s)),
        last.s.large().len() > k1.s.large().len(),
    ensures
        walks_anew(ordered, k, from, last, Ok(to), s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_applied_anew(q, t, s) && ordered
            == order_is_read(q.names) implies carries(
        k,
        from,
        last,
        to,
        q,
        t,
        applied(q, t, s),
    ) by {
        lemma_marked_at(k, from, one, k1, mid, s, cols, q, w, t);
    }
}

/// The walk of its lists takes no mark away.
#[verifier::spinoff_prover]
proof fn lemma_marked_at(
    k: Kql,
    from: Table,
    one: Table,
    k1: Kql,
    mid: Table,
    s: Stage,
    cols: Seq<(String, Type)>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        !from.open,
        is_first(one, cols),
        s.is matches Does::Apply(x, _, _) && x.asked matches Some(asked) && known(cols)
            == passed_of(known(from.columns@), asked@),
        walks_stage(k, one, k1, mid, expansion(s)),
        at_work(k, from, q, t),
        sees(q, w),
        covers_applied_anew(q, t, s),
    ensures
        k1.s.large().len() >= k.s.large().len(),
{
    hide(covers_anew);
    hide(covers_expansion);
    hide(after_stages);
    hide(expanded);
    let none: Record = Seq::empty();
    let pass = none_passed(cols);
    let (ex, first) = (expansion(s), one_of(t, cols, none, pass));
    assert(covers_apart(q, t, s)) by {
        reveal_with_fuel(covers_applied_anew, 1);
    }
    lemma_none_passed(cols);
    assert(is_passed(q, t, s, cols, none, pass));
    lemma_one_at_work(k, from, one, q, t, cols, none, pass);
    assert(covers_one(q, t, s, cols, none, pass)) by {
        reveal_with_fuel(covers_applied_anew, 1);
    }
    assert(covers_stage(q, first, ex)) by {
        reveal_with_fuel(covers_stage, 1);
    }
    assert(carries(k, one, k1, mid, q, first, after_stage(q, first, ex)));
}

// ------------------------------------------------------------------ where there is none
/// An `mv-apply` of another kind is not covered here.
pub(in crate::kql) proof fn lemma_anew_none(ordered: bool, k: Kql, from: Table, s: Stage)
    requires
        s.is matches Does::Apply(x, of, _) && (x.asked is None || x.index is Some || x.limit is Some
            || !kinds_anew(of@) || from.open || from.order@.len() > 0 || !from.copies.keeps_none()),
    ensures
        walks_anew(ordered, k, from, k, Err(from), s),
{
    assert forall|q: Asked, t: Tabled| #[trigger]
        at_work(k, from, q, t) implies !covers_applied_anew(q, t, s) by {
        reveal_with_fuel(covers_applied_anew, 1);
    }
}

/// Nor one whose lists are neither columns nor computed.
pub(in crate::kql) proof fn lemma_anew_not_expanded(
    ordered: bool,
    k: Kql,
    from: Table,
    one: Table,
    s: Stage,
    cols: Seq<(String, Type)>,
)
    requires
        s.is matches Does::Apply(x, _, _) && x.asked matches Some(asked) && known(cols)
            == passed_of(known(from.columns@), asked@) && !are_plain_lists(known(cols), x) && !(
        super::super::computed::are_computed(known(cols), x) && forall|i: int|
            0 <= i < x.lists@.len() ==> !has_column(
                known(cols),
                #[trigger] super::super::computed::hides_as(x, i),
            )),
    ensures
        walks_anew(ordered, k, from, k, Err(from), s),
{
    assert forall|q: Asked, t: Tabled| #[trigger]
        at_work(k, from, q, t) implies !covers_applied_anew(q, t, s) by {
        reveal_with_fuel(covers_applied_anew, 1);
        if covers_apart(q, t, s) {
            let none: Record = Seq::empty();
            let pass = none_passed(cols);
            lemma_none_passed(cols);
            assert(is_passed(q, t, s, cols, none, pass));
            assert(covers_one(q, t, s, cols, none, pass));
        }
    }
}

} // verus!
