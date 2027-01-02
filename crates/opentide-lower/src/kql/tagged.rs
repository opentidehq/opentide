//! `union` with `withsource` (#5243): the column that says which table a row is of.
//!
//! A table of such a `union` is its own rows, each with the name of the table beside its
//! columns ([`leg_gives`]). The name comes from the query or is a number ([`names_legs`]), and
//! no table has a column of the name that `withsource` gives ([`tag_apart`]): Kusto refuses
//! that one.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{self, staying};
use opentide_semantics::value::{Record, Text, Value, over, with};
use vstd::prelude::*;

use super::meaning::tables::finds::{not_called, tag_first};
use super::meaning::tables::joined::{
    columns_in, has_typed, in_none, leg_names, tag_of, union_columns, union_rows, unioned,
};
use super::meaning::tables::rows::{has_column, in_any_order};
use super::meaning::{Asked, Tabled};
use super::sourced::lemma_map_read;
use super::staged::{all_fit, bare, bare_rows, gives, gives_so, lemma_gives, runs};
use super::tree::{Leg, Primary, Stands, Union};
use super::types::{Table, Type};
use super::united::{merges, plain_names, unites};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::told::lemma_all_stay;
use crate::told::rows::{lemma_map_on, within};

verus! {

/// The column of `withsource` with the names of the tables, those of the legs after that of
/// the table before the `union`.
pub(in crate::kql) open spec fn tags_of(first: bool, of: Union) -> Option<(Text, Seq<Text>)> {
    match of.tag {
        Some(tag) => Some(
            (
                tag@,
                leg_names(
                    of,
                    if first {
                        Some("union_arg0"@)
                    } else {
                        None
                    },
                ),
            ),
        ),
        None => None,
    }
}

/// Whether the walk has the name of a leg that is a table of the workspace.
pub(in crate::kql) open spec fn names_legs(of: Seq<Leg>) -> bool {
    forall|k: int|
        0 <= k < of.len() && (#[trigger] of[k]).called is None ==> !(
        of[k].of.is matches Primary::Named(n) && n.stands is Nothing)
}

/// Whether the column that says which table a row is of is one that no table has.
pub(in crate::kql) open spec fn tag_apart(
    all: Seq<Tabled>,
    tags: Option<(Text, Seq<Text>)>,
) -> bool {
    match tags {
        Some((name, names)) => {
            &&& all.len() > 1
            &&& names.len() == all.len()
            &&& name.len() > 0
            &&& doubled(name) == name
            &&& in_none(columns_in(all), name)
        },
        None => true,
    }
}

/// The columns of a `union` with that one.
pub(in crate::kql) open spec fn known_in(all: Seq<Tabled>, tags: Option<(Text, Seq<Text>)>) -> Seq<
    (Text, Type),
> {
    let columns = union_columns(columns_in(all), false);
    match tags {
        Some((name, _)) => tag_first(columns, name),
        None => columns,
    }
}

/// Columns of which none has a name are all kept.
pub(in crate::kql) proof fn lemma_tag_first(columns: Seq<(Text, Type)>, name: Text)
    requires
        !has_column(columns, name),
    ensures
        tag_first(columns, name) == seq![(name, Type::Str)] + columns,
{
    lemma_all_kept(columns, name);
}

proof fn lemma_all_kept(columns: Seq<(Text, Type)>, name: Text)
    requires
        !has_column(columns, name),
    ensures
        columns.filter(not_called(name)) == columns,
    decreases columns.len(),
{
    reveal(Seq::filter);
    if columns.len() > 0 {
        let rest = columns.drop_last();
        assert(!has_column(rest, name)) by {
            if has_column(rest, name) {
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == name;
                assert(columns[i].0 == name);
            }
        }
        lemma_all_kept(rest, name);
        assert(columns.last() == columns[columns.len() - 1]);
        assert(columns.filter(not_called(name)) =~= rest.push(columns.last()));
        assert(rest.push(columns.last()) =~= columns);
    }
}

/// No column of the `union` has the name that none of the tables has.
pub(in crate::kql) proof fn lemma_tag_free(
    of: Seq<Seq<(Text, Type)>>,
    out: Seq<(Text, Type)>,
    name: Text,
)
    requires
        merges(of, of.len(), 0, out),
    ensures
        has_column(out, name) == !in_none(of, name),
{
    if has_column(out, name) {
        let k = choose|k: int| 0 <= k < out.len() && (#[trigger] out[k]).0 == name;
        assert(has_typed(of, out[k].0, out[k].1));
        let (i, m) = choose|i: int, m: int|
            0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (
                out[k].0,
                out[k].1,
            );
        assert(of[i][m].0 == name);
        assert(has_column(of[i], name));
    }
    if !in_none(of, name) {
        let i = choose|i: int| 0 <= i < of.len() && has_column(#[trigger] of[i], name);
        let m = choose|m: int| 0 <= m < of[i].len() && (#[trigger] of[i][m]).0 == name;
        assert(out.contains(of[i][m]));
        let k = choose|k: int| 0 <= k < out.len() && out[k] == of[i][m];
        assert(out[k].0 == name);
    }
}

/// What the `union` of such tables is.
pub(in crate::kql) proof fn lemma_tagged_is(
    q: Asked,
    all: Seq<Tabled>,
    tags: Option<(Text, Seq<Text>)>,
)
    requires
        unites(q, all),
        tag_apart(all, tags),
        merges(columns_in(all), all.len(), 0, union_columns(columns_in(all), false)),
    ensures
        ({
            let u = unioned(q, all, false, tags);
            &&& u.columns == known_in(all, tags)
            &&& u.stored == Map::<Text, Text>::empty()
            &&& u.may == in_any_order(union_rows(q.names, all, known_in(all, tags), false, tags))
            &&& plain_names(u.columns)
        }),
{
    let columns = union_columns(columns_in(all), false);
    assert(columns_in(all).len() == all.len());
    if let Some((name, _)) = tags {
        lemma_tag_free(columns_in(all), columns, name);
        lemma_tag_first(columns, name);
        let known = known_in(all, tags);
        assert forall|m: int| 0 <= m < known.len() implies doubled((#[trigger] known[m]).0)
            == known[m].0 by {
            if m > 0 {
                assert(known[m] == columns[m - 1]);
            }
        }
    }
}

// ------------------------------------------------------------------ one table
/// A row with the name of its table.
pub(in crate::kql) open spec fn with_tag(tag: Option<(Text, Text)>, row: Record) -> Record {
    match tag {
        Some((name, called)) => with(row, name, Value::Str(called)),
        None => row,
    }
}

/// Whether these are rows that a table may have, each with the name of the table.
pub(in crate::kql) open spec fn are_tagged(
    q: Asked,
    t: Tabled,
    tag: Option<(Text, Text)>,
    had: Seq<Record>,
    rows: Seq<Record>,
) -> bool {
    &&& (t.may)(Ok::<Seq<Record>, Stop>(had))
    &&& all_fit(q, t, had)
    &&& rows.len() == had.len()
    &&& forall|j: int| 0 <= j < rows.len() ==> #[trigger] rows[j] == with_tag(tag, had[j])
}

/// Whether a plan gives such rows, or a stop that the table may have.
pub(in crate::kql) open spec fn leg_gives(
    q: Asked,
    t: Tabled,
    tag: Option<(Text, Text)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
) -> bool {
    match table(w, p, at) {
        Err(stop) => (t.may)(Err::<Seq<Record>, Stop>(stop)),
        Ok(rows) => exists|had: Seq<Record>| #[trigger] are_tagged(q, t, tag, had, bare_rows(rows)),
    }
}

/// Whether a plan of a draft does, in every run.
#[verifier::opaque]
pub(in crate::kql) open spec fn gives_leg(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    tag: Option<(Text, Text)>,
) -> bool {
    forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && bare(at) ==> #[trigger] leg_gives(
            q,
            t,
            tag,
            w,
            p,
            at,
        )
}

/// A plan of a table gives its rows with no name.
pub(in crate::kql) proof fn lemma_leg_plain(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
)
    requires
        gives(j, named, q, t),
        t.beside is None,
    ensures
        gives_leg(j, named, q, t, None),
{
    reveal(gives_leg);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && bare(at) implies #[trigger] leg_gives(
        q,
        t,
        None,
        w,
        p,
        at,
    ) by {
        lemma_gives(j, named, q, t, w, p, at);
        if let Ok(rows) = table(w, p, at) {
            assert(are_tagged(q, t, None, bare_rows(rows), bare_rows(rows)));
        }
    }
}

/// Whether a term is this text.
pub(in crate::kql) open spec fn is_text(of: Term, text: Text) -> bool {
    forall|x: means_as::Term| #[trigger]
        says_term(of.formal(), x) ==> x == means_as::Term::Const(Value::Str(text))
}

/// Whether a plan sets these columns in the rows of another.
pub(in crate::kql) open spec fn is_map(
    j: formal::Json,
    of: formal::Json,
    set: Seq<(String, Term)>,
) -> bool {
    is_node(j, "map"@, seq![("input"@, of), ("set"@, each_pair(set))])
}

/// Whether a plan sets a column to a text in the rows of another.
pub(in crate::kql) open spec fn sets_text(
    j: formal::Json,
    of: formal::Json,
    name: Text,
    text: Text,
) -> bool {
    exists|set: Seq<(String, Term)>| #[trigger]
        is_map(j, of, set) && set.len() == 1 && set[0].0@ == name && is_text(set[0].1, text)
}

/// Such a plan gives the rows of the table with its name.
pub(in crate::kql) proof fn lemma_leg_tagged(
    j: formal::Json,
    of: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    name: Text,
    called: Text,
)
    requires
        gives(of, named, q, t),
        sets_text(j, of, name, called),
        t.beside is None,
    ensures
        gives_leg(j, named, q, t, Some((name, called))),
{
    reveal(gives_leg);
    let tag = Some((name, called));
    let set = choose|set: Seq<(String, Term)>| #[trigger]
        is_map(j, of, set) && set.len() == 1 && set[0].0@ == name && is_text(set[0].1, called);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && bare(at) implies #[trigger] leg_gives(
        q,
        t,
        tag,
        w,
        p,
        at,
    ) by {
        lemma_map_read(j, of, set, p);
        if let means_as::Plan::Map { input, set: made, keep, drop } = p {
            lemma_gives(of, named, q, t, w, *input, at.part(0));
            let values = |row: Record| seq![Value::Str(called)];
            let good = |row: Record| true;
            assert forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k
                    < made.len() implies #[trigger] crate::told::gives(
                w,
                made[k].1,
                here,
                values(here.row)[k],
            ) by {
                assert(made[0].1 == means_as::Term::Const(Value::Str(called)));
                crate::told::lemma_text_worth(w, set[0].1, here, called);
            }
            lemma_map_on(w, p, at, values, good);
            if let Ok(before) = table(w, *input, at.part(0)) {
                let after = bare_rows(table(w, p, at)->Ok_0);
                let had = bare_rows(before);
                assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] == with_tag(
                    tag,
                    had[i],
                ) by {
                    let row = before[i].row;
                    assert(had[i] == row);
                    assert(staying(row, keep, drop) == row) by {
                        let stays = |c: (Text, Value)|
                            !nodes::names_it(drop, c.0) && match keep {
                                Some(of) => nodes::names_it(of, c.0),
                                None => true,
                            };
                        assert forall|n: int| 0 <= n < row.len() implies stays(
                            #[trigger] row[n],
                        ) by {
                            assert(!drop.names.contains(row[n].0));
                        }
                        lemma_all_stay(row, stays);
                    }
                    let one = seq![(name, Value::Str(called))];
                    assert(Seq::new(made.len(), |k: int| (made[k].0, values(row)[k])) =~= one);
                    assert(one.drop_last() =~= Seq::<(Text, Value)>::empty());
                    assert(over(row, one.drop_last()) == row);
                    assert(over(row, one) == with(row, name, Value::Str(called)));
                }
                assert(are_tagged(q, t, tag, had, after));
            }
        }
    }
}

// ------------------------------------------------------------------ what the code makes
/// Whether a table is another with the name of it in a column, where that one has no column
/// for a copy or an order alone.
pub(in crate::kql) open spec fn is_tagged(
    from: Table,
    to: Table,
    name: Text,
    called: Text,
) -> bool {
    from.copies.keeps_none() && from.order@.len() == 0 ==> to.copies.keeps_none() && to.order@.len()
        == 0 && to.open == from.open && sets_text(
        to.plan.formal(),
        from.plan.formal(),
        name,
        called,
    )
}

/// Whether the tables of a `union` are put together as its `withsource` says.
pub(in crate::kql) open spec fn all_tagged(
    from: Seq<Table>,
    to: Seq<Table>,
    tags: Option<(Text, Seq<Text>)>,
) -> bool {
    &&& to.len() == from.len()
    &&& match tags {
        Some((name, names)) => names.len() == from.len() && forall|i: int|
            0 <= i < to.len() ==> is_tagged(from[i], #[trigger] to[i], name, names[i]),
        None => to == from,
    }
}

} // verus!
