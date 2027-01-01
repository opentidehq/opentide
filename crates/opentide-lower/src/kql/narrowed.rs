//! `project-away` and `project-keep` (#5243): the lowering of a stage that takes columns away
//! by their names makes the rows that KQL's meaning allows, and the columns that KQL says the
//! table has after it.
//!
//! What is covered is a list of names, each of the table's where all its columns are known. A
//! name with a `*` is not. A column that `project-keep` leaves and that has no value is not in
//! the row that a module makes, as after a `project` ([`super::projected`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::env::{Fate, Scope, Stop, as_map, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, with};
use vstd::prelude::*;

use super::Kql;
use super::extended::{bared, lemma_bare_each};
use super::frame::known;
use super::meaning::tables::named::same_but_nulls;
use super::meaning::tables::rows::{exactly, has_column, names_of, only_columns, then};
use super::meaning::tables::{
    by_pattern, dropped, fewer, is_left, kept_alone, listed_names, moved, names_among,
};
use super::meaning::{Asked, Tabled, found, kept_as};
use super::projected::{has_text, lemma_held};
use super::staged::{
    after_stage, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands,
    walks_stage,
};
use super::tree::{Column, Does, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::{lemma_drops, lemma_projects};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each as each_name, each_pair, says_plan};
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_with_in_order, lemma_with_map,
    less,
};
use crate::told::outcomes;
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether the proof covers a stage that leaves some columns: each is given by its name, and
/// one of the table's where all of them are known. None begins with a `$`, which a module
/// writes twice. A column that is kept has no `.` in its
/// name: where a row does not have such a one, the name reads a part of another column.
pub(in crate::kql) open spec fn covers_fewer(t: Tabled, of: Seq<Column>, keep: bool) -> bool {
    &&& !by_pattern(of)
    &&& forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches Column::Named(n) ==> {
            &&& t.open || found(t.columns, n@) is Some
            &&& doubled(n@) == n@
            &&& keep ==> !n@.contains('.')
        })
}

// ------------------------------------------------------------------ the names
/// Some names as they read.
pub(in crate::kql) open spec fn read(names: Seq<String>) -> Seq<Text> {
    names.map_values(|n: String| n@)
}

/// Whether some texts are the names listed, and no other.
pub(in crate::kql) open spec fn lists(names: Seq<String>, of: Seq<Column>) -> bool {
    forall|c: Text| #[trigger] read(names).contains(c) <==> names_among(of, c)
}

pub(in crate::kql) proof fn lemma_named_among(of: Seq<Column>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        of[i] matches Column::Named(n) ==> names_among(of, n@),
{
}

/// One text more.
pub(in crate::kql) proof fn lemma_listed_more(before: Seq<String>, after: Seq<String>)
    requires
        after.len() == before.len() + 1,
        after.drop_last() == before,
    ensures
        forall|c: Text| #[trigger] has_text(before, c) ==> has_text(after, c),
        has_text(after, after.last()@),
{
    reveal(has_text);
    assert forall|c: Text| #[trigger] has_text(before, c) implies has_text(after, c) by {
        let j = choose|j: int| 0 <= j < before.len() && (#[trigger] before[j])@ == c;
        assert(after[j] == before[j]);
    }
    assert(after[after.len() - 1] == after.last());
}

pub(in crate::kql) proof fn lemma_all_listed(names: Seq<String>, of: Seq<Column>)
    requires
        !by_pattern(of),
        forall|j: int| 0 <= j < names.len() ==> names_among(of, (#[trigger] names[j])@),
        forall|j: int|
            0 <= j < of.len() ==> ((#[trigger] of[j]) matches Column::Named(n) ==> has_text(
                names,
                n@,
            )),
    ensures
        lists(names, of),
{
    let all = read(names);
    assert forall|c: Text| #[trigger] all.contains(c) <==> names_among(of, c) by {
        if all.contains(c) {
            let j = choose|j: int| 0 <= j < all.len() && all[j] == c;
            assert(names[j]@ == c);
        }
        if names_among(of, c) {
            let i = choose|i: int|
                0 <= i < of.len() && match #[trigger] of[i] {
                    Column::Named(n) => n@ == c,
                    Column::Like(p) => opentide_semantics::nodes::fits_name(p@, c),
                };
            assert(!(of[i] is Like));
            assert(has_text(names, c));
            reveal(has_text);
            let j = choose|j: int| 0 <= j < names.len() && (#[trigger] names[j])@ == c;
            assert(all[j] == c);
        }
    }
}

/// One column more, that is left or is not.
pub(in crate::kql) proof fn lemma_left_more(
    columns: Seq<(String, Type)>,
    of: Seq<Column>,
    keep: bool,
    i: int,
    before: Seq<(String, Type)>,
    after: Seq<(String, Type)>,
)
    requires
        0 <= i < columns.len(),
        known(before) == known(columns).take(i).filter(is_left(of, keep)),
        names_among(of, columns[i].0@) == keep ==> after.len() == before.len() + 1
            && after.drop_last() == before && after.last().0@ == columns[i].0@ && after.last().1
            == columns[i].1,
        names_among(of, columns[i].0@) != keep ==> after == before,
    ensures
        known(after) == known(columns).take(i + 1).filter(is_left(of, keep)),
{
    reveal(Seq::filter);
    let more = known(columns).take(i + 1);
    assert(more.drop_last() =~= known(columns).take(i));
    assert(more.last() == (columns[i].0@, columns[i].1));
    if names_among(of, columns[i].0@) == keep {
        assert(known(after) =~= known(before).push(more.last())) by {
            assert forall|j: int| 0 <= j < before.len() implies #[trigger] after[j]
                == before[j] by {
                assert(after.drop_last()[j] == before[j]);
            }
        }
    }
}

/// The type of a column among some and one more.
proof fn lemma_found_push(columns: Seq<(Text, Type)>, last: (Text, Type), name: Text)
    ensures
        found(columns.push(last), name) == match found(columns, name) {
            Some(ty) => Some(ty),
            None => if last.0 == name {
                Some(last.1)
            } else {
                None
            },
        },
    decreases columns.len(),
{
    let all = columns.push(last);
    reveal_with_fuel(found, 2);
    if columns.len() > 0 {
        assert(all[0] == columns[0]);
        assert(all.drop_first() =~= columns.drop_first().push(last));
        lemma_found_push(columns.drop_first(), last, name);
    } else {
        assert(all[0] == last);
        assert(all.drop_first() =~= Seq::empty());
        assert(found(all.drop_first(), name) is None);
    }
}

/// A column that is left has its type, and no other is there.
proof fn lemma_found_left(columns: Seq<(Text, Type)>, of: Seq<Column>, keep: bool, name: Text)
    ensures
        found(columns.filter(is_left(of, keep)), name) == if names_among(of, name) == keep {
            found(columns, name)
        } else {
            None
        },
    decreases columns.len(),
{
    reveal(Seq::filter);
    if columns.len() > 0 {
        let (rest, last) = (columns.drop_last(), columns.last());
        lemma_found_left(rest, of, keep, name);
        assert(rest.push(last) =~= columns);
        lemma_found_push(rest, last, name);
        lemma_found_push(rest.filter(is_left(of, keep)), last, name);
    }
}

/// A column that has a type is one of them.
proof fn lemma_found_there(columns: Seq<(Text, Type)>, name: Text)
    ensures
        found(columns, name) is Some <==> has_column(columns, name),
        names_of(columns).contains(name) <==> has_column(columns, name),
    decreases columns.len(),
{
    let names = names_of(columns);
    if names.contains(name) {
        let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
        assert(columns[i].0 == name);
    }
    if has_column(columns, name) {
        let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
        assert(names[i] == name);
    }
    if columns.len() > 0 {
        let rest = columns.drop_first();
        lemma_found_there(rest, name);
        if has_column(rest, name) {
            let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == name;
            assert(columns[i + 1].0 == name);
        }
        if has_column(columns, name) && columns[0].0 != name {
            let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
            assert(rest[i - 1].0 == name);
        }
    }
}

/// The names that a stage lists, as the meaning has them.
proof fn lemma_listed_names(of: Seq<Column>, name: Text)
    requires
        !by_pattern(of),
    ensures
        listed_names(of).contains(name) <==> names_among(of, name),
{
    let names = listed_names(of);
    if names.contains(name) {
        let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
        assert(!(of[i] is Like));
    }
    if names_among(of, name) {
        let i = choose|i: int|
            0 <= i < of.len() && match #[trigger] of[i] {
                Column::Named(n) => n@ == name,
                Column::Like(p) => opentide_semantics::nodes::fits_name(p@, name),
            };
        assert(!(of[i] is Like));
        assert(names[i] == name);
    }
}

/// Of a name listed, what the proof covers says.
proof fn lemma_covered_name(t: Tabled, of: Seq<Column>, keep: bool, name: Text)
    requires
        covers_fewer(t, of, keep),
        names_among(of, name),
    ensures
        t.open || found(t.columns, name) is Some,
        doubled(name) == name,
        keep ==> !name.contains('.'),
{
    let i = choose|i: int|
        0 <= i < of.len() && match #[trigger] of[i] {
            Column::Named(n) => n@ == name,
            Column::Like(p) => opentide_semantics::nodes::fits_name(p@, name),
        };
    assert(!(of[i] is Like));
}

/// The names that `project-keep` keeps are those listed.
proof fn lemma_kept_names(t: Tabled, of: Seq<Column>, name: Text)
    requires
        covers_fewer(t, of, true),
    ensures
        (if t.open {
            listed_names(of)
        } else {
            names_of(t.columns.filter(is_left(of, true)))
        }).contains(name) <==> names_among(of, name),
{
    lemma_listed_names(of, name);
    lemma_found_left(t.columns, of, true, name);
    lemma_found_there(t.columns.filter(is_left(of, true)), name);
    if names_among(of, name) {
        lemma_covered_name(t, of, true, name);
    }
}

// ------------------------------------------------------------------ the rows
/// A row of some columns alone has each, with what the name reads.
pub(in crate::kql) proof fn lemma_only(row: Record, names: Seq<Text>)
    requires
        forall|c: Text| #[trigger] names.contains(c) ==> doubled(c) == c,
    ensures
        ({
            let made = as_map(only_columns(Map::empty(), row, names));
            forall|c: Text| #[trigger]
                made.contains_key(c) == names.contains(c) && (names.contains(c) ==> made[c]
                    == column(Value::Map(row), c))
        }),
    decreases names.len(),
{
    let made = only_columns(Map::empty(), row, names);
    if names.len() > 0 {
        let (rest, last) = (names.drop_last(), names.last());
        assert forall|c: Text| #[trigger] rest.contains(c) implies doubled(c) == c by {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == c;
            assert(names[i] == c);
            assert(names.contains(c));
        }
        lemma_only(row, rest);
        assert(names[names.len() - 1] == last);
        assert(names.contains(last));
        let before = only_columns(Map::empty(), row, rest);
        assert(kept_as(Map::empty(), last) == last);
        lemma_with_map(before, last, column(Value::Map(row), last));
        assert(made == with(before, last, column(Value::Map(row), last)));
        assert(as_map(made) == as_map(before).insert(last, column(Value::Map(row), last)));
        assert forall|c: Text| #[trigger]
            as_map(made).contains_key(c) == names.contains(c) && (names.contains(c) ==> as_map(
                made,
            )[c] == column(Value::Map(row), c)) by {
            assert(names.contains(c) <==> rest.contains(c) || c == last) by {
                if names.contains(c) {
                    let i = choose|i: int| 0 <= i < names.len() && names[i] == c;
                    if i < rest.len() {
                        assert(rest[i] == c);
                    }
                }
                if rest.contains(c) {
                    let i = choose|i: int| 0 <= i < rest.len() && rest[i] == c;
                    assert(names[i] == c);
                }
                assert(names[names.len() - 1] == last);
            }
            assert(as_map(before).contains_key(c) == rest.contains(c));
            if c != last && rest.contains(c) {
                assert(as_map(before)[c] == column(Value::Map(row), c));
            }
        }
    } else {
        assert(made =~= Seq::empty());
        assert(as_map(made) =~= Map::empty());
        assert forall|c: Text| #[trigger]
            as_map(made).contains_key(c) == names.contains(c) && (names.contains(c) ==> as_map(
                made,
            )[c] == column(Value::Map(row), c)) by {
            assert(!names.contains(c));
        }
    }
}

/// What the module leaves of a row: the columns listed, or the others.
spec fn rest_of(row: Record, of: Seq<Column>, keep: bool) -> Record {
    row.filter(|c: (Text, Value)| names_among(of, c.0) == keep)
}

/// Its columns are those of the row that are left, as they are.
proof fn lemma_rest(row: Record, of: Seq<Column>, keep: bool)
    requires
        in_order(row),
    ensures
        in_order(rest_of(row, of, keep)),
        forall|c: Text| #[trigger]
            as_map(rest_of(row, of, keep)).contains_key(c) <==> as_map(row).contains_key(c)
                && names_among(of, c) == keep,
        forall|c: Text|
            as_map(rest_of(row, of, keep)).contains_key(c) ==> #[trigger] as_map(
                rest_of(row, of, keep),
            )[c] == as_map(row)[c],
{
    let gone = |c: Text| names_among(of, c) != keep;
    let left = |c: (Text, Value)| !gone(c.0);
    let same = |c: (Text, Value)| names_among(of, c.0) == keep;
    assert(left =~= same);
    assert(rest_of(row, of, keep) == less(row, gone));
    lemma_less_map(row, gone);
    lemma_filter_in_order(row, left);
}

/// What a `map` that sets nothing makes of a row is what is left of it.
proof fn lemma_only_stays(
    row: Record,
    set: Seq<(Text, means_as::Term)>,
    stay: Option<means_as::Naming>,
    drop: means_as::Naming,
    of: Seq<Column>,
    keep: bool,
    values: Seq<Value>,
)
    requires
        set.len() == 0,
        says_names(stay, drop, of, keep),
    ensures
        set_on(row, set, stay, drop, values) == rest_of(row, of, keep),
{
    let same = |c: (Text, Value)|
        !names_it(drop, c.0) && match stay {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    let left = |c: (Text, Value)| names_among(of, c.0) == keep;
    assert(staying(row, stay, drop) == row.filter(same));
    assert forall|c: (Text, Value)| #[trigger] same(c) == left(c) by {
        if keep {
            assert(stay->0.names.contains(c.0) <==> names_among(of, c.0));
        } else {
            assert(drop.names.contains(c.0) <==> names_among(of, c.0));
        }
    }
    assert(same =~= left);
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= Seq::empty());
}

/// Whether a `map` keeps just the names listed, or takes those away.
spec fn says_names(
    stay: Option<means_as::Naming>,
    drop: means_as::Naming,
    of: Seq<Column>,
    keep: bool,
) -> bool {
    &&& drop.like.len() == 0
    &&& if keep {
        &&& drop.names.len() == 0
        &&& stay matches Some(all) && all.like.len() == 0 && forall|c: Text| #[trigger]
            all.names.contains(c) <==> names_among(of, c)
    } else {
        &&& stay is None
        &&& forall|c: Text| #[trigger] drop.names.contains(c) <==> names_among(of, c)
    }
}

/// A row that `project-keep` leaves is the meaning's but for columns with no value.
proof fn lemma_kept_row(t: Tabled, row: Record, of: Seq<Column>)
    requires
        covers_fewer(t, of, true),
        in_order(row),
    ensures
        same_but_nulls(
            rest_of(row, of, true),
            only_columns(
                Map::empty(),
                row,
                if t.open {
                    listed_names(of)
                } else {
                    names_of(t.columns.filter(is_left(of, true)))
                },
            ),
        ),
{
    let names = if t.open {
        listed_names(of)
    } else {
        names_of(t.columns.filter(is_left(of, true)))
    };
    let (a, b) = (rest_of(row, of, true), only_columns(Map::empty(), row, names));
    lemma_rest(row, of, true);
    assert forall|c: Text| #[trigger] names.contains(c) implies doubled(c) == c by {
        lemma_kept_names(t, of, c);
        lemma_covered_name(t, of, true, c);
    }
    lemma_only(row, names);
    assert forall|c: Text| #[trigger] as_map(a).contains_key(c) implies as_map(b).contains_key(c)
        && as_map(a)[c] == as_map(b)[c] by {
        lemma_kept_names(t, of, c);
        lemma_column_there(row, c);
        assert(names.contains(c));
        assert(as_map(b).contains_key(c));
        assert(as_map(b)[c] == column(Value::Map(row), c));
        assert(as_map(a)[c] == as_map(row)[c]);
    }
    assert forall|c: Text| #[trigger]
        as_map(b).contains_key(c) && !as_map(a).contains_key(c) implies one(as_map(b)[c]) is Missing
        && !c.contains('.') by {
        lemma_kept_names(t, of, c);
        lemma_covered_name(t, of, true, c);
        lemma_held(row, c);
    }
}

/// A row that `project-away` leaves is the meaning's.
proof fn lemma_dropped_row(t: Tabled, row: Record, of: Seq<Column>)
    requires
        covers_fewer(t, of, false),
    ensures
        rest_of(row, of, false) == dropped(
            Map::empty(),
            row,
            t.columns.filter(is_left(of, false)),
            t.columns,
            listed_names(of),
        ),
{
    let left = t.columns.filter(is_left(of, false));
    let (known, named) = (t.columns, listed_names(of));
    let stored = Map::<Text, Text>::empty();
    let same = |c: (Text, Value)|
        !(exists|i: int|
            0 <= i < known.len() && !has_column(left, (#[trigger] known[i]).0) && kept_as(
                stored,
                known[i].0,
            ) == c.0) && !(exists|j: int|
            0 <= j < named.len() && kept_as(stored, #[trigger] named[j]) == c.0);
    let rest = |c: (Text, Value)| names_among(of, c.0) == false;
    assert(dropped(stored, row, left, known, named) == row.filter(same));
    assert forall|c: (Text, Value)| #[trigger] same(c) == rest(c) by {
        lemma_listed_names(of, c.0);
        lemma_found_left(known, of, false, c.0);
        lemma_found_there(left, c.0);
        lemma_found_there(known, c.0);
        if named.contains(c.0) {
            let j = choose|j: int| 0 <= j < named.len() && named[j] == c.0;
            lemma_covered_name(t, of, false, c.0);
            assert(kept_as(stored, named[j]) == c.0);
        } else {
            assert forall|j: int| 0 <= j < named.len() implies kept_as(stored, #[trigger] named[j])
                != c.0 by {
                assert(named.contains(named[j]));
                lemma_listed_names(of, named[j]);
                lemma_covered_name(t, of, false, named[j]);
            }
            assert forall|i: int|
                0 <= i < known.len() && !has_column(left, (#[trigger] known[i]).0) implies kept_as(
                stored,
                known[i].0,
            ) != c.0 by {
                let name = known[i].0;
                assert(has_column(known, name));
                lemma_found_there(known, name);
                lemma_found_left(known, of, false, name);
                lemma_found_there(left, name);
                lemma_covered_name(t, of, false, name);
            }
        }
    }
    assert(same =~= rest);
}

/// Every text of the columns that are left is there.
proof fn lemma_rest_fits(q: Asked, t: Tabled, row: Record, of: Seq<Column>, keep: bool)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        covers_fewer(t, of, keep),
    ensures
        fits_row(q, fewer(q, t, keep, of), rest_of(row, of, keep)),
{
    let u = fewer(q, t, keep, of);
    let made = rest_of(row, of, keep);
    lemma_rest(row, of, keep);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        made,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(made)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_found_left(t.columns, of, keep, name);
        let c = doubled(name);
        assert(kept_as(t.stored, name) == c);
        assert(found(t.columns, name) == Some(Type::Str));
        assert(as_map(row).contains_key(c) && !(one(as_map(row)[c]) is Missing));
        if c != name {
            assert(doubled(c) != c);
            if names_among(of, name) {
                lemma_covered_name(t, of, keep, name);
            }
            if names_among(of, c) {
                lemma_covered_name(t, of, keep, c);
            }
        }
        assert(as_map(made).contains_key(c));
        assert(as_map(made)[c] == as_map(row)[c]);
    }
}

/// Rows that are each one of its own.
pub(in crate::kql) proof fn lemma_one_each(
    n: nat,
    f: spec_fn(int) -> Record,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] g(i) == Ok::<Seq<Record>, Stop>(seq![f(i)]),
    ensures
        each_row(n, g) == Ok::<Seq<Record>, Stop>(Seq::new(n, f)),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_one_each(m, f, g);
        assert(g(m as int) == Ok::<Seq<Record>, Stop>(seq![f(m as int)]));
        assert(Seq::new(m, f) + seq![f(m as int)] =~= Seq::new(n, f));
    } else {
        assert(Seq::new(0, f) =~= Seq::empty());
    }
}

/// The rows left of some are what the stage allows of them.
proof fn lemma_rest_allowed(q: Asked, t: Tabled, rows: Seq<Record>, of: Seq<Column>, keep: bool)
    requires
        (t.may)(Ok(rows)),
        t.stored == Map::<Text, Text>::empty(),
        covers_fewer(t, of, keep),
        forall|i: int| 0 <= i < rows.len() ==> in_order(#[trigger] rows[i]),
    ensures
        (fewer(q, t, keep, of).may)(Ok(Seq::new(rows.len(), |i: int| rest_of(rows[i], of, keep)))),
{
    let out = Seq::new(rows.len(), |i: int| rest_of(rows[i], of, keep));
    let left = t.columns.filter(is_left(of, keep));
    let named = listed_names(of);
    let f = Ok::<Seq<Record>, Stop>(out);
    if keep {
        let names = if t.open {
            named
        } else {
            names_of(left)
        };
        assert forall|i: int| 0 <= i < rows.len() implies same_but_nulls(
            #[trigger] out[i],
            only_columns(t.stored, rows[i], names),
        ) by {
            lemma_kept_row(t, rows[i], of);
        }
        assert(kept_alone(t.stored, names)(rows)(f));
    } else {
        let one = |r: Record| dropped(t.stored, r, left, t.columns, named);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] out[i] == one(rows[i]) by {
            lemma_dropped_row(t, rows[i], of);
        }
        assert(out =~= rows.map_values(one));
    }
    assert((t.may)(Ok::<Seq<Record>, Stop>(rows)));
}

/// Such a `map` gives what the stage allows, at one place.
proof fn lemma_narrowed_here(
    q: Asked,
    t: Tabled,
    of: Seq<Column>,
    keep: bool,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_fewer(t, of, keep),
        t.stored == Map::<Text, Text>::empty(),
        p matches means_as::Plan::Map { input, set, keep: stay, drop } && gives_so(
            q,
            t,
            w,
            *input,
            at.part(0),
        ) && set.len() == 0 && says_names(stay, drop, of, keep),
    ensures
        gives_so(q, fewer(q, t, keep, of), w, p, at),
{
    let u = fewer(q, t, keep, of);
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep: stay, drop } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
            },
            Ok(rows) => {
                let all = bare_rows(rows);
                let f = |i: int|
                    mapped(w, set, stay, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
                let pick = |i: int| bared(f(i));
                let made = |i: int| rest_of(all[i], of, keep);
                let good = |row: Record| fits_row(q, u, row);
                assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pick(i) == Ok::<
                    Seq<Record>,
                    Stop,
                >(seq![made(i)]) && good(made(i)) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(all[i] == rows[i].row);
                    assert(fits_row(q, t, all[i]));
                    let vs = set_fates(w, set, here);
                    assert(vs =~= Seq::empty());
                    assert(outcomes::in_order(vs) is Ok);
                    let values = outcomes::in_order(vs)->Ok_0;
                    lemma_only_stays(all[i], set, stay, drop, of, keep, values);
                    lemma_rest_fits(q, t, all[i], of, keep);
                    assert(pick(i)->Ok_0 =~= seq![made(i)]);
                }
                lemma_bare_each(rows.len(), f, pick, good);
                lemma_one_each(rows.len(), made, pick);
                assert forall|i: int| 0 <= i < all.len() implies in_order(#[trigger] all[i]) by {
                    assert(fits_row(q, t, all[i]));
                }
                lemma_rest_allowed(q, t, all, of, keep);
                let out = Seq::new(rows.len(), made);
                assert(out =~= Seq::new(all.len(), |i: int| rest_of(all[i], of, keep)));
                assert forall|j: int| 0 <= j < out.len() implies fits_row(
                    q,
                    u,
                    #[trigger] out[j],
                ) by {
                    assert(pick(j) == Ok::<Seq<Record>, Stop>(seq![made(j)]));
                    assert(out[j] == made(j) && good(made(j)));
                }
            },
        }
    }
}

// ------------------------------------------------------------------ the stage
/// Whether a table is another without the columns listed, or with those alone.
pub(in crate::kql) open spec fn is_narrowed(
    from: Table,
    to: Table,
    of: Seq<Column>,
    keep: bool,
) -> bool {
    &&& known(to.columns@) == known(from.columns@).filter(is_left(of, keep))
    &&& to.open == (from.open && !keep)
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& typed_split(from.split@) ==> typed_split(to.split@)
    &&& exists|names: Seq<String>| #[trigger]
        lists(names, of) && is_node(
            to.plan.formal(),
            "map"@,
            seq![
                ("input"@, from.plan.formal()),
                ("set"@, each_pair(Seq::empty())),
                (
                    if keep {
                        "keep"@
                    } else {
                        "drop"@
                    },
                    each_name(names),
                ),
            ],
        )
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_narrowed_plan(
    q: Asked,
    t: Tabled,
    of: Seq<Column>,
    keep: bool,
    named: Seq<(Text, formal::Json)>,
    from: Table,
    to: Table,
)
    requires
        covers_fewer(t, of, keep),
        t.stored == Map::<Text, Text>::empty(),
        is_narrowed(from, to, of, keep),
        gives(from.plan.formal(), named, q, t),
    ensures
        gives(to.plan.formal(), named, q, fewer(q, t, keep, of)),
{
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
    let more = fewer(q, t, keep, of);
    let word = if keep {
        "keep"@
    } else {
        "drop"@
    };
    let none = Seq::<(String, Term)>::empty();
    let names = choose|names: Seq<String>| #[trigger]
        lists(names, of) && is_node(
            r,
            "map"@,
            seq![("input"@, j), ("set"@, each_pair(none)), (word, each_name(names))],
        );
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && bare(at) implies #[trigger] gives_so(
        q,
        more,
        w,
        p,
        at,
    ) by {
        if keep {
            lemma_projects(r, j, none, names, p);
        } else {
            lemma_drops(r, j, names, p);
        }
        if let means_as::Plan::Map { input, set, keep: stay, drop } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            let listed = if keep {
                stay->0.names
            } else {
                drop.names
            };
            assert(listed =~= read(names));
            assert(says_names(stay, drop, of, keep));
            lemma_narrowed_here(q, t, of, keep, w, p, at);
        }
    }
}

/// What the lowering of `project-away` and `project-keep` makes is such a `map` of the table
/// it had.
pub(in crate::kql) proof fn lemma_narrowed(
    k: Kql,
    from: Table,
    to: Table,
    of: Seq<Column>,
    keep: bool,
    s: Stage,
)
    requires
        s.is matches Does::Fewer(keeps, columns) && keeps == keep && columns@ == of,
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_narrowed(from, to, of, keep),
    ensures
        walks_stage(k, from, k, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
            q,
            t,
            s,
        ) implies carries(k, from, k, to, q, t, after_stage(q, t, s)) by {
        let u = fewer(q, t, keep, of);
        assert(after_stage(q, t, s) == u);
        assert(at_work(k, to, q, u));
        if stands(k, from, q, t) {
            lemma_narrowed_plan(q, t, of, keep, k.s.named(), from, to);
        }
    }
}

// ------------------------------------------------------------------ the order of the columns
/// Whether each is a name of a column: the lowering puts those in the order of a
/// `project-reorder` as the meaning does.
pub(in crate::kql) open spec fn are_there(columns: Seq<(Text, Type)>, of: Seq<Column>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches Column::Named(n) && found(columns, n@) is Some)
}

/// One name alone.
pub(in crate::kql) proof fn lemma_one_named(of: Column, name: Text)
    ensures
        names_among(seq![of], name) == match of {
            Column::Named(n) => n@ == name,
            Column::Like(p) => opentide_semantics::nodes::fits_name(p@, name),
        },
{
    assert(seq![of][0] == of);
}

/// The type of a column among some and others after them.
proof fn lemma_found_after(a: Seq<(Text, Type)>, b: Seq<(Text, Type)>, name: Text)
    ensures
        found(a + b, name) == match found(a, name) {
            Some(ty) => Some(ty),
            None => found(b, name),
        },
    decreases a.len(),
{
    if a.len() > 0 {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_found_after(a.drop_first(), b, name);
    } else {
        assert(a + b =~= b);
    }
}

/// A name has the type it had, whatever the order of the columns.
pub(in crate::kql) proof fn lemma_found_moved(
    columns: Seq<(Text, Type)>,
    of: Seq<Column>,
    name: Text,
)
    ensures
        found(moved(columns, of), name) == found(columns, name),
    decreases of.len(),
{
    if of.len() > 0 {
        let first = seq![of[0]];
        let (come, stay) = (
            columns.filter(is_left(first, true)),
            columns.filter(is_left(first, false)),
        );
        lemma_found_left(columns, first, true, name);
        lemma_found_left(columns, first, false, name);
        lemma_found_moved(stay, of.drop_first(), name);
        lemma_found_after(come, moved(stay, of.drop_first()), name);
    }
}

/// The rows are what they were: a plan says nothing of the order of the columns.
pub(in crate::kql) proof fn lemma_reordered(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Column>,
    s: Stage,
)
    requires
        s.is matches Does::Reorder(columns, _) && columns@ == of,
        to == (Table { columns: to.columns, ..from }),
        known(to.columns@) == moved(known(from.columns@), of),
        super::frame::goes_on(k, after),
    ensures
        walks_stage(k, from, after, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
            q,
            t,
            s,
        ) implies carries(k, from, after, to, q, t, after_stage(q, t, s)) by {
        let u = Tabled { columns: moved(t.columns, of), ..t };
        assert(!by_pattern(of));
        assert(after_stage(q, t, s) == u);
        super::staged::lemma_at_work_on(k, after, from, q, t);
        assert(at_work(after, to, q, u));
        if stands(k, from, q, t) {
            super::staged::lemma_more_named(
                from.plan.formal(),
                k.s.named(),
                after.s.named(),
                q,
                t,
            );
            lemma_found_everywhere(q, t, u, from.plan.formal(), after.s.named(), of);
        }
    }
}

/// What a plan gives of a table is so of one whose columns are in another order.
proof fn lemma_found_everywhere(
    q: Asked,
    t: Tabled,
    u: Tabled,
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    of: Seq<Column>,
)
    requires
        u == (Tabled { columns: moved(t.columns, of), ..t }),
        gives(j, named, q, t),
    ensures
        gives(j, named, q, u),
{
    reveal(gives);
    assert forall|name: Text| #[trigger] found(u.columns, name) == found(t.columns, name) by {
        lemma_found_moved(t.columns, of, name);
    }
    assert forall|row: Record| #[trigger] fits_row(q, t, row) implies fits_row(q, u, row) by {
        assert forall|name: Text| #[trigger]
            found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
            row,
        ).contains_key(kept_as(u.stored, name)) && !(one(
            as_map(row)[kept_as(u.stored, name)],
        ) is Missing) by {
            assert(found(t.columns, name) == Some(Type::Str));
        }
    }
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && bare(at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        assert(gives_so(q, t, w, p, at));
        if let Ok(rows) = table(w, p, at) {
            let all = bare_rows(rows);
            assert forall|i: int| 0 <= i < all.len() implies fits_row(q, u, #[trigger] all[i]) by {
                assert(fits_row(q, t, all[i]));
            }
        }
    }
}

/// A column of the table by its name is covered.
proof fn check_a_name_is_covered(t: Tabled, name: String, keep: bool)
    requires
        doubled(name@) == name@,
        found(t.columns, name@) is Some,
        !name@.contains('.'),
    ensures
        covers_fewer(t, seq![Column::Named(name)], keep),
{
}

} // verus!
