//! `project-rename` (#5243): the lowering of a stage that gives columns new names makes the
//! rows that KQL's meaning allows, and the columns that KQL says the table has after it.
//!
//! What is covered is a list of pairs whose old names are columns that the table is known to
//! have, all renamed at once: `a=b, b=a` swaps two. Kusto refuses the other lists of a table
//! whose columns are known.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::env::{Fate, Scope, Stop, as_map};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, with};
use vstd::prelude::*;

use super::Kql;
use super::extended::{bared, lemma_bare_each};
use super::frame::known;
use super::meaning::tables::named::same_but_nulls;
use super::meaning::tables::rows::then;
use super::meaning::tables::{
    new_name, put_renamed, renamed, renamed_row, renamed_rows, with_new_name,
};
use super::meaning::{Asked, Tabled, found, kept_as};
use super::narrowed::{lemma_one_each, read};
use super::projected::{has_text, lemma_filled};
use super::staged::{
    after_stage, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands,
    walks_stage,
};
use super::tree::{Does, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::lemma_replaces;
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each as each_name, each_pair, says_plan, says_term};
use crate::told::applied::{
    lemma_filter_in_order, lemma_less_map, lemma_over_in_order, lemma_over_map, lemma_with_map,
    less,
};
use crate::told::outcomes;
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};

verus! {

pub(in crate::kql) type Pairs = Seq<(String, String)>;

// ------------------------------------------------------------------ what is covered
/// Whether a name is one of the old ones.
pub(in crate::kql) open spec fn is_old(of: Pairs, name: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1@ == name
}

/// Whether it is one of the new ones.
pub(in crate::kql) open spec fn is_new(of: Pairs, name: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0@ == name
}

/// No name is given twice.
pub(in crate::kql) open spec fn all_differ(of: Pairs) -> bool {
    forall|a: int, b: int|
        0 <= a < b < of.len() ==> (#[trigger] of[a]).0@ != (#[trigger] of[b]).0@ && of[a].1@
            != of[b].1@
}

/// Whether a column of this name is one of some.
pub(in crate::kql) open spec fn has_name(columns: Seq<(String, Type)>, name: Text) -> bool {
    exists|n: int| 0 <= n < columns.len() && (#[trigger] columns[n]).0@ == name
}

/// Whether Kusto takes these pairs of a table with these columns.
pub(in crate::kql) open spec fn renames(columns: Seq<(String, Type)>, of: Pairs) -> bool {
    &&& all_differ(of)
    &&& forall|j: int|
        0 <= j < of.len() ==> has_name(columns, (#[trigger] of[j]).1@) && (has_name(
            columns,
            of[j].0@,
        ) ==> is_old(of, of[j].0@))
}

/// Whether the proof covers a rename: each old name is a column of the table and one that
/// the query is known to write, no name is given twice, none is that of a column that stays,
/// and none begins with a `$`, which a module writes twice.
pub(in crate::kql) open spec fn covers_rename(q: Asked, t: Tabled, of: Pairs) -> bool {
    &&& all_differ(of)
    &&& forall|i: int|
        0 <= i < of.len() ==> {
            let (new, old) = ((#[trigger] of[i]).0@, of[i].1@);
            &&& doubled(new) == new && doubled(old) == old
            &&& found(t.columns, old) is Some
            &&& found(t.columns, new) is Some ==> is_old(of, new)
            &&& q.names.contains(old)
        }
}

// ------------------------------------------------------------------ the names
/// A name is found where a column has it.
proof fn lemma_has_name(columns: Seq<(String, Type)>, name: Text)
    ensures
        found(known(columns), name) is Some <==> has_name(columns, name),
    decreases columns.len(),
{
    let all = known(columns);
    if columns.len() > 0 {
        let rest = columns.drop_first();
        lemma_has_name(rest, name);
        assert(all.drop_first() =~= known(rest));
        assert(all[0].0 == columns[0].0@);
        if has_name(rest, name) {
            let n = choose|n: int| 0 <= n < rest.len() && (#[trigger] rest[n]).0@ == name;
            assert(columns[n + 1].0@ == name);
        }
        if has_name(columns, name) && columns[0].0@ != name {
            let n = choose|n: int| 0 <= n < columns.len() && (#[trigger] columns[n]).0@ == name;
            assert(rest[n - 1].0@ == name);
        }
    }
}

/// Pairs that Kusto does not take of a table are not covered.
pub(in crate::kql) proof fn lemma_refused(columns: Seq<(String, Type)>, of: Pairs)
    requires
        !renames(columns, of),
    ensures
        forall|q: Asked, t: Tabled|
            t.columns == known(columns) ==> !#[trigger] covers_rename(q, t, of),
{
    assert forall|q: Asked, t: Tabled|
        t.columns == known(columns) implies !#[trigger] covers_rename(q, t, of) by {
        if covers_rename(q, t, of) {
            assert forall|j: int| 0 <= j < of.len() implies has_name(columns, (#[trigger] of[j]).1@)
                && (has_name(columns, of[j].0@) ==> is_old(of, of[j].0@)) by {
                lemma_has_name(columns, of[j].1@);
                lemma_has_name(columns, of[j].0@);
            }
        }
    }
}

/// The new name of a column is that of the only pair that has its old one.
pub(in crate::kql) proof fn lemma_new_name(
    columns: Seq<(String, Type)>,
    of: Pairs,
    name: Text,
    at: int,
)
    requires
        renames(columns, of),
        0 <= at <= of.len(),
        at < of.len() ==> of[at].1@ == name,
        at == of.len() ==> !is_old(of, name),
    ensures
        new_name(of, name) == if at < of.len() {
            of[at].0@
        } else {
            name
        },
{
    lemma_new_of(of, name, at);
}

proof fn lemma_new_of(of: Pairs, name: Text, at: int)
    requires
        all_differ(of),
        0 <= at <= of.len(),
        at < of.len() ==> of[at].1@ == name,
        at == of.len() ==> !is_old(of, name),
    ensures
        new_name(of, name) == if at < of.len() {
            of[at].0@
        } else {
            name
        },
{
    if at < of.len() {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1@ == name;
        assert(of[at].1@ == name);
        assert(i == at) by {
            if i < at {
                assert(of[i].1@ != of[at].1@);
            } else if at < i {
                assert(of[at].1@ != of[i].1@);
            }
        }
    }
}

/// The column that has a name after a rename.
proof fn lemma_found_renamed(columns: Seq<(Text, Type)>, of: Pairs, name: Text)
    requires
        all_differ(of),
        forall|i: int|
            0 <= i < of.len() ==> (found(columns, (#[trigger] of[i]).0@) is Some ==> is_old(
                of,
                of[i].0@,
            )),
    ensures
        forall|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0@ == name ==> found(
                columns.map_values(with_new_name(of)),
                name,
            ) == found(columns, of[i].1@),
        !is_new(of, name) ==> found(columns.map_values(with_new_name(of)), name) == if is_old(
            of,
            name,
        ) {
            None
        } else {
            found(columns, name)
        },
    decreases columns.len(),
{
    let all = columns.map_values(with_new_name(of));
    if columns.len() > 0 {
        let rest = columns.drop_first();
        let c = columns[0].0;
        assert forall|i: int| 0 <= i < of.len() implies (found(rest, (#[trigger] of[i]).0@) is Some
            ==> is_old(of, of[i].0@)) by {
            if found(rest, of[i].0@) is Some {
                assert(found(columns, of[i].0@) is Some);
            }
        }
        lemma_found_renamed(rest, of, name);
        assert(all.drop_first() =~= rest.map_values(with_new_name(of)));
        assert(all[0] == (new_name(of, c), columns[0].1));
        let at = if is_old(of, c) {
            choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1@ == c
        } else {
            of.len() as int
        };
        lemma_new_of(of, c, at);
        assert forall|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0@ == name implies found(
            all,
            name,
        ) == found(columns, of[i].1@) by {
            if at < of.len() {
                assert(of[at].1@ == c);
                if at < i {
                    assert(of[at].0@ != of[i].0@ && of[at].1@ != of[i].1@);
                } else if i < at {
                    assert(of[i].0@ != of[at].0@ && of[i].1@ != of[at].1@);
                }
            } else {
                assert(of[i].1@ != c);
                if c == name {
                    assert(found(columns, of[i].0@) is Some);
                }
            }
        }
        if !is_new(of, name) {
            if at < of.len() {
                assert(of[at].0@ != name);
            }
        }
    } else {
        assert(all =~= Seq::empty());
    }
}

/// Whether some texts are the old names that are not new ones too.
pub(in crate::kql) open spec fn goes(names: Seq<String>, of: Pairs) -> bool {
    forall|c: Text| #[trigger] read(names).contains(c) <==> is_old(of, c) && !is_new(of, c)
}

pub(in crate::kql) proof fn lemma_all_gone(names: Seq<String>, of: Pairs)
    requires
        forall|j: int|
            0 <= j < names.len() ==> is_old(of, (#[trigger] names[j])@) && !is_new(of, names[j]@),
        forall|j: int|
            0 <= j < of.len() && !is_new(of, (#[trigger] of[j]).1@) ==> has_text(names, of[j].1@),
    ensures
        goes(names, of),
{
    let all = read(names);
    assert forall|c: Text| #[trigger] all.contains(c) <==> is_old(of, c) && !is_new(of, c) by {
        if all.contains(c) {
            let j = choose|j: int| 0 <= j < all.len() && all[j] == c;
            assert(names[j]@ == c);
        }
        if is_old(of, c) && !is_new(of, c) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1@ == c;
            assert(has_text(names, c));
            reveal(has_text);
            let j = choose|j: int| 0 <= j < names.len() && (#[trigger] names[j])@ == c;
            assert(all[j] == c);
        }
    }
}

/// Whether some columns are set to those with the old names.
pub(in crate::kql) open spec fn sets_names(set: Seq<(String, Term)>, of: Pairs) -> bool {
    &&& set.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> (#[trigger] set[i]).0@ == of[i].0@ && forall|x: means_as::Term|
         #[trigger]
            says_term(set[i].1.formal(), x) ==> x == means_as::Term::Field(of[i].1@, None)
}

/// The same of what the module says.
spec fn sets_fields(set: Seq<(Text, means_as::Term)>, of: Pairs) -> bool {
    &&& set.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> #[trigger] set[i] == (of[i].0@, means_as::Term::Field(of[i].1@, None))
}

// ------------------------------------------------------------------ the rows
/// The element of a list of one is no list of one.
proof fn lemma_one_twice(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_twice(items[0]);
        }
    }
}

/// What a new column gets.
spec fn got(row: Record, of: Pairs, i: int) -> Value {
    one(column(Value::Map(row), of[i].1@))
}

/// The row that the module makes.
spec fn made_row(row: Record, of: Pairs) -> Record {
    over(
        row.filter(|c: (Text, Value)| !(is_old(of, c.0) && !is_new(of, c.0))),
        Seq::new(of.len(), |i: int| (of[i].0@, got(row, of, i))),
    )
}

/// Its columns: each new one with what the old one had, and those that no pair names.
proof fn lemma_made_row(row: Record, of: Pairs)
    requires
        in_order(row),
        all_differ(of),
    ensures
        in_order(made_row(row, of)),
        forall|i: int|
            0 <= i < of.len() ==> as_map(made_row(row, of)).contains_key((#[trigger] of[i]).0@)
                && as_map(made_row(row, of))[of[i].0@] == got(row, of, i),
        forall|c: Text|
            !is_new(of, c) ==> (#[trigger] as_map(made_row(row, of)).contains_key(c) <==> as_map(
                row,
            ).contains_key(c) && !is_old(of, c)) && (as_map(made_row(row, of)).contains_key(c)
                ==> as_map(made_row(row, of))[c] == as_map(row)[c]),
{
    let away = |c: Text| is_old(of, c) && !is_new(of, c);
    let left = |c: (Text, Value)| !away(c.0);
    let same = |c: (Text, Value)| !(is_old(of, c.0) && !is_new(of, c.0));
    assert(left =~= same);
    let stay = less(row, away);
    let set = Seq::new(of.len(), |i: int| (of[i].0@, got(row, of, i)));
    let names = Seq::new(of.len(), |i: int| of[i].0@);
    assert(made_row(row, of) == over(stay, set));
    lemma_less_map(row, away);
    lemma_filter_in_order(row, left);
    lemma_over_in_order(stay, set);
    lemma_over_map(stay, set);
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(of[i].0@ != of[j].0@);
    }
    lemma_filled(set, names);
    let made = made_row(row, of);
    assert forall|i: int| 0 <= i < of.len() implies as_map(made).contains_key((#[trigger] of[i]).0@)
        && as_map(made)[of[i].0@] == got(row, of, i) by {
        assert(names[i] == of[i].0@);
        assert(set[i].1 == got(row, of, i));
    }
    assert forall|c: Text| !is_new(of, c) implies (#[trigger] as_map(made).contains_key(c)
        <==> as_map(row).contains_key(c) && !is_old(of, c)) && (as_map(made).contains_key(c)
        ==> as_map(made)[c] == as_map(row)[c]) by {
        if as_map(set).contains_key(c) {
            let i = choose|i: int| 0 <= i < set.len() && #[trigger] names[i] == c;
            assert(of[i].0@ == c);
        }
        assert(as_map(stay).contains_key(c) <==> as_map(row).contains_key(c) && !away(c));
    }
}

/// The columns that the meaning sets over others.
#[verifier::spinoff_prover]
proof fn lemma_put_renamed(row: Record, into: Record, of: Pairs, n: nat)
    requires
        n <= of.len(),
        all_differ(of),
        forall|i: int|
            0 <= i < of.len() ==> doubled((#[trigger] of[i]).0@) == of[i].0@ && doubled(of[i].1@)
                == of[i].1@,
    ensures
        ({
            let made = as_map(put_renamed(Map::empty(), Map::empty(), row, into, of, n));
            &&& forall|i: int|
                0 <= i < n ==> made.contains_key((#[trigger] of[i]).0@) && made[of[i].0@] == column(
                    Value::Map(row),
                    of[i].1@,
                )
            &&& forall|c: Text|
                (forall|i: int| 0 <= i < n ==> (#[trigger] of[i]).0@ != c) ==> (
                #[trigger] made.contains_key(c) == as_map(into).contains_key(c)) && made[c]
                    == as_map(into)[c]
        }),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_put_renamed(row, into, of, m);
        let before = put_renamed(Map::empty(), Map::empty(), row, into, of, m);
        let p = of[m as int];
        assert(kept_as(Map::empty(), p.0@) == p.0@);
        assert(kept_as(Map::empty(), p.1@) == p.1@);
        lemma_with_map(before, p.0@, column(Value::Map(row), p.1@));
        let v = column(Value::Map(row), p.1@);
        let after = put_renamed(Map::empty(), Map::empty(), row, into, of, n);
        assert(after == with(before, p.0@, v));
        assert forall|i: int| 0 <= i < n implies as_map(after).contains_key((#[trigger] of[i]).0@)
            && as_map(after)[of[i].0@] == column(Value::Map(row), of[i].1@) by {
            if i < m {
                assert(of[i].0@ != of[m as int].0@);
                assert(as_map(before).contains_key(of[i].0@));
                assert(as_map(before)[of[i].0@] == column(Value::Map(row), of[i].1@));
            }
        }
        assert forall|c: Text| (forall|i: int| 0 <= i < n ==> (#[trigger] of[i]).0@ != c) implies (
        #[trigger] as_map(after).contains_key(c) == as_map(into).contains_key(c)) && as_map(
            after,
        )[c] == as_map(into)[c] by {
            assert(of[m as int].0@ != c);
            assert(forall|i: int| 0 <= i < m ==> (#[trigger] of[i]).0@ != c);
            assert(as_map(before).contains_key(c) == as_map(into).contains_key(c));
            assert(as_map(before)[c] == as_map(into)[c]);
        }
    }
}

/// A row that the module makes is the meaning's, but that a list of one is its element.
proof fn lemma_renamed_row(row: Record, of: Pairs)
    requires
        in_order(row),
        all_differ(of),
        forall|i: int|
            0 <= i < of.len() ==> doubled((#[trigger] of[i]).0@) == of[i].0@ && doubled(of[i].1@)
                == of[i].1@,
    ensures
        same_but_nulls(made_row(row, of), renamed_row(Map::empty(), Map::empty(), row, of)),
{
    let none = Map::<Text, Text>::empty();
    let (a, b) = (made_row(row, of), renamed_row(none, none, row, of));
    let named = |c: Text| is_old(of, c) || is_new(of, c);
    let without = |c: (Text, Value)| !named(c.0);
    let same = |c: (Text, Value)|
        !(exists|i: int|
            0 <= i < of.len() && (kept_as(none, (#[trigger] of[i]).1@) == c.0 || kept_as(
                none,
                of[i].0@,
            ) == c.0));
    assert forall|c: (Text, Value)| #[trigger] same(c) == without(c) by {
        if is_old(of, c.0) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1@ == c.0;
            assert(kept_as(none, of[i].1@) == c.0);
        }
        if is_new(of, c.0) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0@ == c.0;
            assert(kept_as(none, of[i].0@) == c.0);
        }
    }
    assert(same =~= without);
    let into = less(row, named);
    assert(b == put_renamed(none, none, row, into, of, of.len()));
    lemma_made_row(row, of);
    lemma_less_map(row, named);
    lemma_put_renamed(row, into, of, of.len());
    assert forall|c: Text|
        (#[trigger] as_map(a).contains_key(c) <==> as_map(b).contains_key(c)) && (as_map(
            a,
        ).contains_key(c) ==> as_map(a)[c] == as_map(b)[c] || as_map(a)[c] == one(
            as_map(b)[c],
        )) by {
        if is_new(of, c) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0@ == c;
            assert(as_map(a)[of[i].0@] == got(row, of, i));
        } else {
            assert(as_map(b).contains_key(c) == as_map(into).contains_key(c));
            assert(as_map(into).contains_key(c) <==> as_map(row).contains_key(c) && !named(c));
        }
    }
}

/// Every text of the columns is there under its new name.
proof fn lemma_renamed_fits(q: Asked, t: Tabled, row: Record, of: Pairs)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        covers_rename(q, t, of),
    ensures
        fits_row(q, renamed(t, of), made_row(row, of)),
{
    let u = renamed(t, of);
    let made = made_row(row, of);
    lemma_stored(t, of);
    lemma_made_row(row, of);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        made,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(made)[kept_as(u.stored, name)],
    ) is Missing) by {
        let c = doubled(name);
        assert(kept_as(u.stored, name) == c);
        lemma_found_renamed(t.columns, of, name);
        if is_new(of, name) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0@ == name;
            let old = of[i].1@;
            assert(found(t.columns, old) == Some(Type::Str) && q.names.contains(old));
            assert(kept_as(t.stored, old) == old);
            crate::told::applied::lemma_column_there(row, old);
            lemma_one_twice(as_map(row)[old]);
            assert(as_map(made)[of[i].0@] == got(row, of, i));
        } else {
            assert(found(t.columns, name) == Some(Type::Str));
            assert(kept_as(t.stored, name) == c);
            assert(as_map(row).contains_key(c));
            if c != name {
                assert(doubled(c) != c);
                assert(!is_new(of, c) && !is_old(of, c));
            }
            assert(as_map(made).contains_key(c));
        }
    }
}

/// No column has another name in the rows, before or after.
proof fn lemma_stored(t: Tabled, of: Pairs)
    requires
        t.stored == Map::<Text, Text>::empty(),
    ensures
        renamed(t, of).stored == Map::<Text, Text>::empty(),
        renamed(t, of).open == t.open,
        renamed(t, of).columns == t.columns.map_values(with_new_name(of)),
        renamed(t, of).may == then(t.may, renamed_rows(Map::empty(), Map::empty(), of)),
{
    assert(renamed(t, of).stored =~= Map::<Text, Text>::empty());
}

/// What the module's `map` makes of a row.
proof fn lemma_mapped_row(
    w: World,
    row: Record,
    here: Scope,
    set: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    of: Pairs,
)
    requires
        here.row == row,
        sets_fields(set, of),
        drop.like.len() == 0,
        forall|c: Text| #[trigger] drop.names.contains(c) <==> is_old(of, c) && !is_new(of, c),
    ensures
        outcomes::in_order(set_fates(w, set, here)) matches Ok(values) && set_on(
            row,
            set,
            None,
            drop,
            values,
        ) == made_row(row, of),
{
    let vs = set_fates(w, set, here);
    let values = Seq::new(of.len(), |i: int| got(row, of, i));
    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == Ok::<Value, Stop>(
        values[i],
    ) by {
        assert(set[i] == (of[i].0@, means_as::Term::Field(of[i].1@, None)));
        let at = here.part(i as nat);
        assert(at.row == row);
        reveal_with_fuel(term, 2);
        assert(term(w, means_as::Term::Field(of[i].1@, None), at) == Ok::<Value, Stop>(
            one(column(Value::Map(at.row), of[i].1@)),
        ));
    }
    lemma_all_there(vs, values);
    let none = None::<means_as::Naming>;
    let same = |c: (Text, Value)|
        !names_it(drop, c.0) && match none {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    let left = |c: (Text, Value)| !(is_old(of, c.0) && !is_new(of, c.0));
    assert(staying(row, none, drop) == row.filter(same));
    assert forall|c: (Text, Value)| #[trigger] same(c) == left(c) by {
        assert(drop.names.contains(c.0) <==> is_old(of, c.0) && !is_new(of, c.0));
    }
    assert(same =~= left);
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= Seq::new(
        of.len(),
        |i: int| (of[i].0@, got(row, of, i)),
    ));
}

/// Values that are all there are what they come to.
pub(in crate::kql) proof fn lemma_all_there(vs: Seq<Fate<Value>>, values: Seq<Value>)
    requires
        vs.len() == values.len(),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Ok::<Value, Stop>(values[i]),
    ensures
        outcomes::in_order(vs) == Ok::<Seq<Value>, Stop>(values),
{
    let f = |i: int| vs[i];
    crate::told::lemma_each(vs.len(), f);
    assert(outcomes::in_order(vs) == opentide_semantics::env::each(vs.len(), |i: int| vs[i]));
    assert forall|i: int| 0 <= i < vs.len() implies (#[trigger] f(i)) is Ok by {
        assert(vs[i] == Ok::<Value, Stop>(values[i]));
    }
    let all = outcomes::in_order(vs)->Ok_0;
    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] all[i] == values[i] by {
        assert(f(i) == Ok::<Value, Stop>(all[i]));
        assert(vs[i] == Ok::<Value, Stop>(values[i]));
    }
    assert(all =~= values);
}

/// The rows made of some are what the stage allows of them.
proof fn lemma_renamed_allowed(q: Asked, t: Tabled, rows: Seq<Record>, of: Pairs)
    requires
        (t.may)(Ok(rows)),
        t.stored == Map::<Text, Text>::empty(),
        covers_rename(q, t, of),
        forall|i: int| 0 <= i < rows.len() ==> in_order(#[trigger] rows[i]),
    ensures
        (renamed(t, of).may)(Ok(Seq::new(rows.len(), |i: int| made_row(rows[i], of)))),
{
    let out = Seq::new(rows.len(), |i: int| made_row(rows[i], of));
    let none = Map::<Text, Text>::empty();
    lemma_stored(t, of);
    assert forall|i: int| 0 <= i < rows.len() implies same_but_nulls(
        #[trigger] out[i],
        renamed_row(none, none, rows[i], of),
    ) by {
        assert(in_order(rows[i]));
        lemma_renamed_row(rows[i], of);
    }
    assert(renamed_rows(none, none, of)(rows)(Ok::<Seq<Record>, Stop>(out)));
    assert((t.may)(Ok::<Seq<Record>, Stop>(rows)));
}

/// Such a `map` gives what the stage allows, at one place.
proof fn lemma_renamed_here(q: Asked, t: Tabled, of: Pairs, w: World, p: means_as::Plan, at: Scope)
    requires
        covers_rename(q, t, of),
        t.stored == Map::<Text, Text>::empty(),
        p matches means_as::Plan::Map { input, set, keep, drop } && gives_so(
            q,
            t,
            w,
            *input,
            at.part(0),
        ) && sets_fields(set, of) && keep is None && drop.like.len() == 0 && forall|c: Text|
         #[trigger]
            drop.names.contains(c) <==> is_old(of, c) && !is_new(of, c),
    ensures
        gives_so(q, renamed(t, of), w, p, at),
{
    let u = renamed(t, of);
    lemma_map_each(w, p, at);
    lemma_stored(t, of);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
            },
            Ok(rows) => {
                let all = bare_rows(rows);
                let f = |i: int|
                    mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
                let pick = |i: int| bared(f(i));
                let made = |i: int| made_row(all[i], of);
                let good = |row: Record| fits_row(q, u, row);
                assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pick(i) == Ok::<
                    Seq<Record>,
                    Stop,
                >(seq![made(i)]) && good(made(i)) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(all[i] == rows[i].row);
                    assert(fits_row(q, t, all[i]));
                    lemma_mapped_row(w, all[i], here, set, drop, of);
                    lemma_renamed_fits(q, t, all[i], of);
                    assert(pick(i)->Ok_0 =~= seq![made(i)]);
                }
                lemma_bare_each(rows.len(), f, pick, good);
                lemma_one_each(rows.len(), made, pick);
                assert forall|i: int| 0 <= i < all.len() implies in_order(#[trigger] all[i]) by {
                    assert(fits_row(q, t, all[i]));
                }
                lemma_renamed_allowed(q, t, all, of);
                let out = Seq::new(rows.len(), made);
                assert(out =~= Seq::new(all.len(), |i: int| made_row(all[i], of)));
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
/// Whether a table is another with these names for the old ones.
pub(in crate::kql) open spec fn is_renamed(from: Table, to: Table, of: Pairs) -> bool {
    &&& known(to.columns@) == known(from.columns@).map_values(with_new_name(of))
    &&& to.open == from.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& typed_split(from.split@) ==> typed_split(to.split@)
    &&& exists|set: Seq<(String, Term)>, drop: Seq<String>|
        #![trigger sets_names(set, of), goes(drop, of)]
        sets_names(set, of) && goes(drop, of) && is_node(
            to.plan.formal(),
            "map"@,
            seq![
                ("input"@, from.plan.formal()),
                ("set"@, each_pair(set)),
                ("drop"@, each_name(drop)),
            ],
        )
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_renamed_plan(
    q: Asked,
    t: Tabled,
    of: Pairs,
    named: Seq<(Text, formal::Json)>,
    from: Table,
    to: Table,
)
    requires
        covers_rename(q, t, of),
        t.stored == Map::<Text, Text>::empty(),
        is_renamed(from, to, of),
        gives(from.plan.formal(), named, q, t),
    ensures
        gives(to.plan.formal(), named, q, renamed(t, of)),
{
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
    let more = renamed(t, of);
    let (set, drop) = choose|set: Seq<(String, Term)>, drop: Seq<String>|
        #![trigger sets_names(set, of), goes(drop, of)]
        sets_names(set, of) && goes(drop, of) && is_node(
            r,
            "map"@,
            seq![("input"@, j), ("set"@, each_pair(set)), ("drop"@, each_name(drop))],
        );
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && bare(at) implies #[trigger] gives_so(
        q,
        more,
        w,
        p,
        at,
    ) by {
        lemma_replaces(r, j, set, drop, p);
        if let means_as::Plan::Map { input, set: sets, keep, drop: gone } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            assert forall|i: int| 0 <= i < of.len() implies #[trigger] sets[i] == (
                of[i].0@,
                means_as::Term::Field(of[i].1@, None),
            ) by {
                assert(set[i].0@ == of[i].0@);
                assert(says_term(set[i].1.formal(), sets[i].1));
            }
            assert(gone.names =~= read(drop));
            lemma_renamed_here(q, t, of, w, p, at);
        }
    }
}

/// What the lowering of `project-rename` makes is such a `map` of the table it had.
pub(in crate::kql) proof fn lemma_renamed(k: Kql, from: Table, to: Table, of: Pairs, s: Stage)
    requires
        s.is matches Does::Rename(pairs) && pairs@ == of,
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_renamed(from, to, of),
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
        let u = renamed(t, of);
        assert(after_stage(q, t, s) == u);
        lemma_stored(t, of);
        assert(at_work(k, to, q, u));
        if stands(k, from, q, t) {
            lemma_renamed_plan(q, t, of, k.s.named(), from, to);
        }
    }
}

/// Two columns that change their names are covered.
proof fn check_a_swap_is_covered(q: Asked, t: Tabled, a: String, b: String)
    requires
        a@ != b@,
        doubled(a@) == a@,
        doubled(b@) == b@,
        found(t.columns, a@) is Some,
        found(t.columns, b@) is Some,
        q.names.contains(a@),
        q.names.contains(b@),
    ensures
        covers_rename(q, t, seq![(a, b), (b, a)]),
{
    let of = seq![(a, b), (b, a)];
    assert(of[0].1@ == b@ && of[1].1@ == a@);
}

} // verus!
