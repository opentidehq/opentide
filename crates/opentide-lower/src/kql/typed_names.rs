//! A `union` whose tables give one name two types (#5243): the names of their columns, each
//! once with its types, as the lowering lists them.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Scope, Stop, Table as Tuples, as_map};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use std::collections::BTreeSet;

use vstd::prelude::*;

use super::distinct::{is_field, lemma_field_here};
use super::frame::known;
use super::meaning::tables::joined::{
    clashes, columns_for, columns_until, has_typed, in_none, is_first_free, more_names, more_types,
    names_in, types_in, union_columns, union_name, with_number, with_types_named,
};
use super::meaning::tables::named::same_but_nulls;
use super::meaning::tables::rows::{has_column, names_of};
use super::meaning::tables::{Kept, as_kql_has, kept_value};
use super::meaning::values::type_name;
use super::projected::lemma_held;
use super::sourced::lemma_as_map_last;
use super::staged::bare_rows;
use super::staged::{is_typed, looks_typed, typed_as, typed_split};
use super::tabular::union::Split;
use super::types::{Table, Type};
use super::united::{all_bare, columns_seen, puts_texts};
use super::united::{lemma_one_twice, lemma_types_in, set_of};
use crate::cql::flow::maps::lemma_replaces;
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair, says_plan, says_term};
use crate::told::applied::{lemma_filter_in_order, lemma_over_in_order, lemma_over_map};
use crate::told::gives as term_gives;
use crate::told::rows::{lemma_map_on, within};

verus! {

/// The list as the meaning reads it.
pub(in crate::kql) open spec fn listed(all: Seq<(String, Vec<Type>)>) -> Seq<(Text, Seq<Type>)> {
    all.map_values(|e: (String, Vec<Type>)| (e.0@, e.1@))
}

/// Each name of the columns of some tables with the types that they give it.
pub(in crate::kql) open spec fn named_types(of: Seq<Seq<(Text, Type)>>) -> Seq<(Text, Seq<Type>)> {
    let names = names_in(of, of.len());
    Seq::new(names.len(), |k: int| (names[k], types_in(of, names[k], of.len())))
}

/// The name of a column for one of several types, where no table has it already.
pub(in crate::kql) open spec fn plain_of(name: Text, ty: Type) -> Text {
    name + "_"@ + type_name(ty)
}

/// The columns that one name of the list becomes.
pub(in crate::kql) open spec fn columns_of(e: (Text, Seq<Type>)) -> Seq<(Text, Type)> {
    if e.1.len() == 1 {
        seq![(e.0, e.1[0])]
    } else {
        e.1.map_values(|ty: Type| (plain_of(e.0, ty), ty))
    }
}

/// The columns that the first `n` names become.
pub(in crate::kql) open spec fn flat(list: Seq<(Text, Seq<Type>)>, n: nat) -> Seq<(Text, Type)>
    decreases n,
{
    if 0 < n <= list.len() {
        flat(list, (n - 1) as nat) + columns_of(list[n - 1])
    } else {
        Seq::empty()
    }
}

pub(in crate::kql) open spec fn lists_name(list: Seq<(Text, Seq<Type>)>, name: Text) -> bool {
    exists|i: int| 0 <= i < list.len() && (#[trigger] list[i]).0 == name
}

/// Whether each name for one of several types is free without a number, and each such type is
/// known.
pub(in crate::kql) open spec fn untaken(list: Seq<(Text, Seq<Type>)>) -> bool {
    forall|k: int, j: int|
        0 <= k < list.len() && list[k].1.len() != 1 && 0 <= j < list[k].1.len() ==> {
            &&& (#[trigger] list[k].1[j]) != Type::Unknown
            &&& !lists_name(list, plain_of(list[k].0, list[k].1[j]))
        }
}

/// The columns of such a list are those that the meaning has.
pub(in crate::kql) proof fn lemma_typed_columns(of: Seq<Seq<(Text, Type)>>)
    requires
        untaken(named_types(of)),
    ensures
        union_columns(of, false) == flat(named_types(of), named_types(of).len()),
{
    lemma_typed_until(of, names_in(of, of.len()).len());
}

proof fn lemma_typed_until(of: Seq<Seq<(Text, Type)>>, n: nat)
    requires
        untaken(named_types(of)),
        n <= names_in(of, of.len()).len(),
    ensures
        columns_until(of, false, n) == flat(named_types(of), n),
    decreases n,
{
    if n > 0 {
        lemma_typed_until(of, (n - 1) as nat);
        let list = named_types(of);
        let k = n - 1;
        let name = names_in(of, of.len())[k];
        let types = types_in(of, name, of.len());
        assert(list[k] == (name, types));
        lemma_types_in(of, name, of.len());
        let named = types.map_values(|ty: Type| (union_name(of, name, ty), ty));
        if types.len() == 1 {
            assert(!clashes(of, name)) by {
                if clashes(of, name) {
                    let (a, b) = choose|a: Type, b: Type|
                        #![trigger has_typed(of, name, a), has_typed(of, name, b)]
                        a != b && has_typed(of, name, a) && has_typed(of, name, b);
                    lemma_has_type(of, name, a);
                    lemma_has_type(of, name, b);
                }
            }
            assert(named =~= columns_of(list[k]));
        } else {
            assert forall|j: int| 0 <= j < types.len() implies union_name(of, name, types[j])
                == plain_of(name, #[trigger] types[j]) by {
                assert(types.len() > 1);
                assert(has_typed(of, name, types[0]) && has_typed(of, name, types[1]));
                assert(types[0] != types[1]);
                let plain = plain_of(name, types[j]);
                assert(list[k].1[j] == types[j]);
                assert(!lists_name(list, plain));
                assert(!names_in(of, of.len()).contains(plain)) by {
                    if names_in(of, of.len()).contains(plain) {
                        let i = choose|i: int|
                            0 <= i < names_in(of, of.len()).len() && names_in(of, of.len())[i]
                                == plain;
                        assert(list[i].0 == plain);
                    }
                }
                lemma_in_no_table(of, plain, of.len());
                assert(in_none(of, plain));
                assert(with_number(plain, 0) == plain);
                assert(is_first_free(of, plain, plain));
                assert forall|free: Text| #[trigger] is_first_free(of, plain, free) implies free
                    == plain by {
                    let n = choose|n: nat| #[trigger]
                        with_number(plain, n) == free && in_none(of, free) && forall|k: nat|
                            k < n ==> !in_none(of, #[trigger] with_number(plain, k));
                    if n > 0 {
                        assert(!in_none(of, with_number(plain, 0)));
                    }
                }
            }
            assert(named =~= columns_of(list[k]));
        }
        assert(columns_for(of, name, false) == named);
    }
}

/// A type that a table gives a name is among its types.
proof fn lemma_has_type(of: Seq<Seq<(Text, Type)>>, name: Text, ty: Type)
    requires
        has_typed(of, name, ty),
    ensures
        types_in(of, name, of.len()).contains(ty),
{
    lemma_types_in(of, name, of.len());
    let (i, m) = choose|i: int, m: int|
        0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (name, ty);
    assert(types_in(of, name, of.len()).contains(of[i][m].1));
}

/// The names of the first `i` tables and the first `m` columns of the next.
pub(in crate::kql) open spec fn names_at(of: Seq<Seq<(Text, Type)>>, i: nat, m: nat) -> Seq<Text> {
    if i < of.len() {
        more_names(names_in(of, i), of[i as int], m)
    } else {
        names_in(of, i)
    }
}

/// The types that those give a name.
pub(in crate::kql) open spec fn types_at(
    of: Seq<Seq<(Text, Type)>>,
    name: Text,
    i: nat,
    m: nat,
) -> Seq<Type> {
    if i < of.len() {
        more_types(types_in(of, name, i), of[i as int], name, m)
    } else {
        types_in(of, name, i)
    }
}

/// Whether a list is the names and types of the first `i` tables and the first `m` columns of
/// the next.
pub(in crate::kql) open spec fn typing(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    m: nat,
    list: Seq<(Text, Seq<Type>)>,
) -> bool {
    let names = names_at(of, i, m);
    &&& i <= of.len()
    &&& i < of.len() ==> m <= of[i as int].len()
    &&& list.len() == names.len()
    &&& forall|k: int|
        0 <= k < list.len() ==> (#[trigger] list[k]) == (names[k], types_at(of, names[k], i, m))
    &&& forall|a: int, b: int| 0 <= a < b < names.len() ==> names[a] != names[b]
}

pub(in crate::kql) proof fn lemma_typing_none(of: Seq<Seq<(Text, Type)>>)
    ensures
        typing(of, 0, 0, Seq::empty()),
{
}

/// The next table begins.
pub(in crate::kql) proof fn lemma_typing_next(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    list: Seq<(Text, Seq<Type>)>,
)
    requires
        i < of.len(),
        typing(of, i, of[i as int].len(), list),
    ensures
        typing(of, i + 1, 0, list),
{
    let n = of[i as int].len();
    assert(names_in(of, i + 1) == names_at(of, i, n));
    assert(names_at(of, i + 1, 0) == names_in(of, i + 1));
    assert forall|name: Text| #[trigger]
        types_at(of, name, i + 1, 0) == types_at(of, name, i, n) by {
        assert(types_in(of, name, i + 1) == types_at(of, name, i, n));
    }
}

/// Of all tables, the list is theirs.
pub(in crate::kql) proof fn lemma_typing_all(
    of: Seq<Seq<(Text, Type)>>,
    list: Seq<(Text, Seq<Type>)>,
)
    requires
        typing(of, of.len(), 0, list),
    ensures
        list == named_types(of),
{
    assert(list =~= named_types(of));
}

/// A column of a name that is there.
pub(in crate::kql) proof fn lemma_typing_there(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    m: nat,
    was: Seq<(Text, Seq<Type>)>,
    is: Seq<(Text, Seq<Type>)>,
    k: int,
)
    requires
        i < of.len(),
        m < of[i as int].len(),
        typing(of, i, m, was),
        0 <= k < was.len(),
        was[k].0 == of[i as int][m as int].0,
        is == if was[k].1.contains(of[i as int][m as int].1) {
            was
        } else {
            was.update(k, (was[k].0, was[k].1.push(of[i as int][m as int].1)))
        },
    ensures
        typing(of, i, m + 1, is),
{
    let c = of[i as int][m as int];
    let names = names_at(of, i, m);
    assert(was[k] == (names[k], types_at(of, names[k], i, m)));
    assert(names.contains(c.0));
    assert(names_at(of, i, m + 1) == names);
    assert forall|j: int| 0 <= j < is.len() implies (#[trigger] is[j]) == (
        names[j],
        types_at(of, names[j], i, m + 1),
    ) by {
        assert(was[j] == (names[j], types_at(of, names[j], i, m)));
        if j != k {
            if j < k {
                assert(names[j] != names[k]);
            } else {
                assert(names[k] != names[j]);
            }
        }
    }
}

/// A column of a new name.
pub(in crate::kql) proof fn lemma_typing_new(
    of: Seq<Seq<(Text, Type)>>,
    i: nat,
    m: nat,
    was: Seq<(Text, Seq<Type>)>,
)
    requires
        i < of.len(),
        m < of[i as int].len(),
        typing(of, i, m, was),
        forall|j: int| 0 <= j < was.len() ==> (#[trigger] was[j]).0 != of[i as int][m as int].0,
    ensures
        typing(of, i, m + 1, was.push((of[i as int][m as int].0, seq![of[i as int][m as int].1]))),
{
    let c = of[i as int][m as int];
    let names = names_at(of, i, m);
    assert(!names.contains(c.0)) by {
        if names.contains(c.0) {
            let j = choose|j: int| 0 <= j < names.len() && names[j] == c.0;
            assert(was[j].0 == c.0);
        }
    }
    lemma_not_yet(types_in(of, c.0, i), names_in(of, i), of[i as int], c.0, m);
    lemma_in_no_table(of, c.0, i);
    let is = was.push((c.0, seq![c.1]));
    let more = names.push(c.0);
    assert(names_at(of, i, m + 1) == more);
    assert(types_at(of, c.0, i, m) =~= Seq::empty());
    assert(types_at(of, c.0, i, m + 1) =~= seq![c.1]);
    assert forall|j: int| 0 <= j < is.len() implies (#[trigger] is[j]) == (
        more[j],
        types_at(of, more[j], i, m + 1),
    ) by {
        if j < was.len() {
            assert(was[j] == (names[j], types_at(of, names[j], i, m)));
            assert(was[j].0 != c.0);
        }
    }
}

/// A name that is not among some and the first `m` of others gets no type from these.
proof fn lemma_not_yet(
    types: Seq<Type>,
    done: Seq<Text>,
    columns: Seq<(Text, Type)>,
    name: Text,
    m: nat,
)
    requires
        m <= columns.len(),
        !more_names(done, columns, m).contains(name),
    ensures
        !done.contains(name),
        more_types(types, columns, name, m) == types,
        forall|j: int| 0 <= j < m ==> (#[trigger] columns[j]).0 != name,
    decreases m,
{
    if m > 0 {
        let before = more_names(done, columns, (m - 1) as nat);
        let now = more_names(done, columns, m);
        let c = columns[m - 1];
        if !before.contains(c.0) {
            assert(now[before.len() as int] == c.0);
            assert forall|x: Text| before.contains(x) implies now.contains(x) by {
                let j = choose|j: int| 0 <= j < before.len() && before[j] == x;
                assert(now[j] == x);
            }
        }
        assert(c.0 != name);
        lemma_not_yet(types, done, columns, name, (m - 1) as nat);
    }
}

/// A name of no table has no type.
proof fn lemma_in_no_table(of: Seq<Seq<(Text, Type)>>, name: Text, n: nat)
    requires
        n <= of.len(),
        !names_in(of, n).contains(name),
    ensures
        types_in(of, name, n) == Seq::<Type>::empty(),
        forall|i: int| 0 <= i < n ==> !has_column(#[trigger] of[i], name),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_not_yet(
            types_in(of, name, i),
            names_in(of, i),
            of[i as int],
            name,
            of[i as int].len(),
        );
        lemma_in_no_table(of, name, i);
    }
}

// ------------------------------------------------------------------ a leg
/// Whether a column of this name is one of several types in the `union`.
pub(in crate::kql) open spec fn is_split_up(split: Seq<Split>) -> spec_fn((Text, Type)) -> bool {
    |c: (Text, Type)| exists|s: int| 0 <= s < split.len() && (#[trigger] split[s]).of@ == c.0
}

/// Whether each column for one of several types has the name with that type and no number.
pub(in crate::kql) open spec fn plainly(split: Seq<Split>) -> bool {
    forall|s: int|
        0 <= s < split.len() ==> (#[trigger] split[s]).now@ == plain_of(split[s].of@, split[s].ty)
}

/// Whether there is one for the type of each such column of a leg.
pub(in crate::kql) open spec fn each_found(split: Seq<Split>, columns: Seq<(Text, Type)>) -> bool {
    forall|i: int|
        0 <= i < columns.len() && is_split_up(split)(#[trigger] columns[i]) ==> exists|s: int|
            0 <= s < split.len() && (#[trigger] split[s]).of@ == columns[i].0 && split[s].ty
                == columns[i].1
}

/// Whether a leg sets, for each of these columns, its name with its type to what it holds.
pub(in crate::kql) open spec fn sets_moved(
    set: Seq<(String, Term)>,
    moved: Seq<(Text, Type)>,
) -> bool {
    &&& set.len() == moved.len()
    &&& forall|m: int|
        0 <= m < set.len() ==> (#[trigger] set[m]).0@ == plain_of(moved[m].0, moved[m].1)
            && is_field(set[m].1, moved[m].0)
}

/// A row as the module of such a leg has it: without the columns of several types, each under
/// its name with its type, as the element where it is a list of one.
pub(in crate::kql) open spec fn retyped(moved: Seq<(Text, Type)>, row: Record) -> Record {
    over(
        row.filter(|c: (Text, Value)| !names_of(moved).contains(c.0)),
        Seq::new(
            moved.len(),
            |m: int| (plain_of(moved[m].0, moved[m].1), one(column(Value::Map(row), moved[m].0))),
        ),
    )
}

/// The `map` of such a leg gives those rows.
pub(in crate::kql) proof fn lemma_retyped_here(
    w: World,
    p: means_as::Plan,
    at: Scope,
    j: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    moved: Seq<(Text, Type)>,
)
    requires
        is_node(
            j,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(set)), ("drop"@, each(gone))],
        ),
        says_plan(j, p),
        sets_moved(set, moved),
        gone.map_values(|n: String| n@) == names_of(moved),
    ensures
        p matches means_as::Plan::Map { input: below, .. } && says_plan(input, *below)
            && match table(w, *below, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(got) && bare_rows(got) == bare_rows(
                rows,
            ).map_values(|row: Record| retyped(moved, row)),
        },
{
    lemma_replaces(j, input, set, gone, p);
    if let means_as::Plan::Map { input: below, set: made, keep, drop } = p {
        let values = |row: Record|
            Seq::new(moved.len(), |m: int| one(column(Value::Map(row), moved[m].0)));
        let good = |row: Record| true;
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < made.len() implies #[trigger] term_gives(
            w,
            made[k].1,
            here,
            values(here.row)[k],
        ) by {
            assert(is_field(set[k].1, moved[k].0));
            assert(made[k].1 == means_as::Term::Field(moved[k].0, None));
            lemma_field_here(w, moved[k].0, here);
        }
        lemma_map_on(w, p, at, values, good);
        if let Ok(before) = table(w, *below, at.part(0)) {
            let after = table(w, p, at)->Ok_0;
            let want = bare_rows(before).map_values(|row: Record| retyped(moved, row));
            assert forall|i: int| 0 <= i < want.len() implies #[trigger] bare_rows(after)[i]
                == want[i] by {
                let row = before[i].row;
                assert(bare_rows(before)[i] == row);
                let stays = |c: (Text, Value)|
                    !nodes::names_it(drop, c.0) && match keep {
                        Some(of) => nodes::names_it(of, c.0),
                        None => true,
                    };
                let left = |c: (Text, Value)| !names_of(moved).contains(c.0);
                assert(stays =~= left);
                assert(Seq::new(made.len(), |k: int| (made[k].0, values(row)[k])) =~= Seq::new(
                    moved.len(),
                    |m: int|
                        (
                            plain_of(moved[m].0, moved[m].1),
                            one(column(Value::Map(row), moved[m].0)),
                        ),
                ));
            }
            assert(bare_rows(after) =~= want);
        }
    }
}

// ------------------------------------------------------------------ the list of entries
pub(in crate::kql) open spec fn has_entry(split: Seq<Split>, of: Text, ty: Type) -> bool {
    exists|s: int| 0 <= s < split.len() && (#[trigger] split[s]).of@ == of && split[s].ty == ty
}

/// Whether the entries are those of the first `n` names of the list and the first `j` types of
/// the next.
pub(in crate::kql) open spec fn splits_part(
    split: Seq<Split>,
    list: Seq<(Text, Seq<Type>)>,
    n: int,
    j: int,
) -> bool {
    &&& plainly(split)
    &&& forall|s: int|
        0 <= s < split.len() ==> exists|k: int|
            0 <= k <= n && k < list.len() && (#[trigger] list[k]).0 == (#[trigger] split[s]).of@
                && list[k].1.len() != 1
    &&& forall|k: int, i: int|
        0 <= k < list.len() && (k < n || k == n && i < j) && list[k].1.len() != 1 && 0 <= i
            < list[k].1.len() ==> has_entry(split, list[k].0, #[trigger] list[k].1[i])
}

/// One entry more.
pub(in crate::kql) proof fn lemma_splits_one(
    was: Seq<Split>,
    is: Seq<Split>,
    list: Seq<(Text, Seq<Type>)>,
    n: int,
    j: int,
)
    requires
        splits_part(was, list, n, j),
        0 <= n < list.len(),
        0 <= j < list[n].1.len(),
        list[n].1.len() != 1,
        is.len() == was.len() + 1,
        is.drop_last() == was,
        is.last().of@ == list[n].0,
        is.last().ty == list[n].1[j],
        is.last().now@ == plain_of(list[n].0, list[n].1[j]),
    ensures
        splits_part(is, list, n, j + 1),
{
    assert forall|s: int| 0 <= s < was.len() implies #[trigger] is[s] == was[s] by {
        assert(is.drop_last()[s] == was[s]);
    }
    let last = was.len() as int;
    assert(is[last] == is.last());
    assert forall|s: int| 0 <= s < is.len() implies exists|k: int|
        0 <= k <= n && k < list.len() && (#[trigger] list[k]).0 == (#[trigger] is[s]).of@
            && list[k].1.len() != 1 by {
        if s < was.len() {
            assert(is[s] == was[s]);
        } else {
            assert(list[n].0 == is[s].of@);
        }
    }
    assert forall|k: int, i: int|
        0 <= k < list.len() && (k < n || k == n && i < j + 1) && list[k].1.len() != 1 && 0 <= i
            < list[k].1.len() implies has_entry(is, list[k].0, #[trigger] list[k].1[i]) by {
        if k == n && i == j {
            assert(is[last].of@ == list[k].0);
        } else {
            assert(has_entry(was, list[k].0, list[k].1[i]));
            let s = choose|s: int|
                0 <= s < was.len() && (#[trigger] was[s]).of@ == list[k].0 && was[s].ty
                    == list[k].1[i];
            assert(is[s] == was[s]);
        }
    }
}

/// The next name begins.
pub(in crate::kql) proof fn lemma_splits_next(
    split: Seq<Split>,
    list: Seq<(Text, Seq<Type>)>,
    n: int,
    j: int,
)
    requires
        splits_part(split, list, n, j),
        0 <= n < list.len(),
        list[n].1.len() == 1 || j >= list[n].1.len(),
    ensures
        splits_part(split, list, n + 1, 0),
{
    assert forall|k: int, i: int|
        0 <= k < list.len() && (k < n + 1 || k == n + 1 && i < 0) && list[k].1.len() != 1 && 0 <= i
            < list[k].1.len() implies has_entry(split, list[k].0, #[trigger] list[k].1[i]) by {
        assert(k < n || k == n && i < j);
    }
}

/// A name that is listed is that of a column.
proof fn lemma_more_from(done: Seq<Text>, columns: Seq<(Text, Type)>, name: Text, m: nat)
    requires
        m <= columns.len(),
        more_names(done, columns, m).contains(name),
    ensures
        done.contains(name) || exists|j: int| 0 <= j < m && (#[trigger] columns[j]).0 == name,
    decreases m,
{
    if m > 0 {
        let before = more_names(done, columns, (m - 1) as nat);
        let now = more_names(done, columns, m);
        if before.contains(name) {
            lemma_more_from(done, columns, name, (m - 1) as nat);
        } else {
            assert(now == before.push(columns[m - 1].0));
            let k = choose|k: int| 0 <= k < now.len() && now[k] == name;
            if k < before.len() {
                assert(before[k] == name);
            }
            assert(columns[m - 1].0 == name);
        }
    }
}

proof fn lemma_names_from(of: Seq<Seq<(Text, Type)>>, name: Text, n: nat)
    requires
        n <= of.len(),
        names_in(of, n).contains(name),
    ensures
        exists|i: int, j: int|
            0 <= i < n && 0 <= j < of[i].len() && (#[trigger] of[i][j]).0 == name,
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_more_from(names_in(of, i), of[i as int], name, of[i as int].len());
        if names_in(of, i).contains(name) {
            lemma_names_from(of, name, i);
        } else {
            let j = choose|j: int|
                0 <= j < of[i as int].len() && (#[trigger] of[i as int][j]).0 == name;
            assert(of[i as int][j].0 == name);
        }
    }
}

/// Whether a name of two types has one that nobody knows.
pub(in crate::kql) open spec fn unknown_clash(of: Seq<Seq<(Text, Type)>>) -> bool {
    exists|name: Text| #[trigger] clashes(of, name) && has_typed(of, name, Type::Unknown)
}

/// A name of several types, or of none, that has a type has two.
proof fn lemma_several(of: Seq<Seq<(Text, Type)>>, name: Text, i: int)
    requires
        types_in(of, name, of.len()).len() != 1,
        0 <= i < types_in(of, name, of.len()).len(),
    ensures
        clashes(of, name),
        has_typed(of, name, types_in(of, name, of.len())[i]),
{
    lemma_types_in(of, name, of.len());
    let types = types_in(of, name, of.len());
    assert(has_typed(of, name, types[0]) && has_typed(of, name, types[1]));
    assert(types[0] != types[1]);
}

pub(in crate::kql) proof fn lemma_unknown_listed(of: Seq<Seq<(Text, Type)>>, k: int)
    requires
        0 <= k < named_types(of).len(),
        named_types(of)[k].1.len() > 1,
        named_types(of)[k].1.contains(Type::Unknown),
    ensures
        unknown_clash(of),
{
    let name = names_in(of, of.len())[k];
    let types = types_in(of, name, of.len());
    assert(named_types(of)[k] == (name, types));
    let i = choose|i: int| 0 <= i < types.len() && types[i] == Type::Unknown;
    lemma_several(of, name, i);
}

/// Whether the names that the query writes have those of the texts among them that a `union`
/// makes.
pub(in crate::kql) open spec fn closed(
    names: vstd::set::Set<Text>,
    list: Seq<(Text, Seq<Type>)>,
) -> bool {
    forall|k: int|
        0 <= k < list.len() && (#[trigger] list[k]).1.len() != 1 && list[k].1.contains(Type::Str)
            && names.contains(list[k].0) ==> names.contains(plain_of(list[k].0, Type::Str))
}

/// Where no column looks typed and no clash has a type that nobody knows, every name is free.
pub(in crate::kql) proof fn lemma_all_free(of: Seq<Seq<(Text, Type)>>)
    requires
        forall|i: int, j: int|
            0 <= i < of.len() && 0 <= j < of[i].len() ==> !is_typed((#[trigger] of[i][j]).0),
        !unknown_clash(of),
    ensures
        untaken(named_types(of)),
{
    let list = named_types(of);
    assert forall|k: int, j: int|
        0 <= k < list.len() && list[k].1.len() != 1 && 0 <= j < list[k].1.len() implies {
        &&& (#[trigger] list[k].1[j]) != Type::Unknown
        &&& !lists_name(list, plain_of(list[k].0, list[k].1[j]))
    } by {
        let name = names_in(of, of.len())[k];
        let ty = list[k].1[j];
        assert(list[k] == (name, types_in(of, name, of.len())));
        lemma_several(of, name, j);
        assert(ty != Type::Unknown);
        let plain = plain_of(name, ty);
        if lists_name(list, plain) {
            let x = choose|x: int| 0 <= x < list.len() && (#[trigger] list[x]).0 == plain;
            assert(names_in(of, of.len())[x] == plain);
            lemma_names_from(of, plain, of.len());
            let (a, b) = choose|a: int, b: int|
                0 <= a < of.len() && 0 <= b < of[a].len() && (#[trigger] of[a][b]).0 == plain;
            assert(typed_as(name, ty, None) == plain);
            assert(looks_typed(plain, ty));
            assert(is_typed(of[a][b].0));
        }
    }
}

/// So are the texts closed, where the query writes those of the clashes.
pub(in crate::kql) proof fn lemma_closed(names: vstd::set::Set<Text>, of: Seq<Seq<(Text, Type)>>)
    requires
        forall|name: Text|
            names.contains(name) && #[trigger] clashes(of, name) && has_typed(of, name, Type::Str)
                ==> names.contains(plain_of(name, Type::Str)),
    ensures
        closed(names, named_types(of)),
{
    let list = named_types(of);
    assert forall|k: int|
        0 <= k < list.len() && (#[trigger] list[k]).1.len() != 1 && list[k].1.contains(Type::Str)
            && names.contains(list[k].0) implies names.contains(plain_of(list[k].0, Type::Str)) by {
        let name = names_in(of, of.len())[k];
        assert(list[k] == (name, types_in(of, name, of.len())));
        let i = choose|i: int| 0 <= i < list[k].1.len() && list[k].1[i] == Type::Str;
        lemma_several(of, name, i);
    }
}

// ------------------------------------------------------------------ the columns of a leg
/// Of the columns of a leg, those whose name has two types.
pub(in crate::kql) open spec fn clashing(of: Seq<Seq<(Text, Type)>>) -> spec_fn(
    (Text, Type),
) -> bool {
    |c: (Text, Type)| clashes(of, c.0)
}

/// The entries of the list split up just those, and there is one for each.
pub(in crate::kql) proof fn lemma_leg_split(of: Seq<Seq<(Text, Type)>>, split: Seq<Split>, i: int)
    requires
        0 <= i < of.len(),
        splits_part(split, named_types(of), named_types(of).len() as int, 0),
    ensures
        each_found(split, of[i]),
        of[i].filter(is_split_up(split)) == of[i].filter(clashing(of)),
{
    let list = named_types(of);
    let columns = of[i];
    assert forall|m: int| 0 <= m < columns.len() implies is_split_up(split)(columns[m]) == clashing(
        of,
    )(#[trigger] columns[m]) && (is_split_up(split)(columns[m]) ==> has_entry(
        split,
        columns[m].0,
        columns[m].1,
    )) by {
        let (name, ty) = columns[m];
        assert(has_typed(of, name, ty)) by {
            assert(of[i][m] == (name, ty));
        }
        lemma_has_type(of, name, ty);
        lemma_types_in(of, name, of.len());
        let types = types_in(of, name, of.len());
        if clashes(of, name) {
            let (a, b) = choose|a: Type, b: Type|
                #![trigger has_typed(of, name, a), has_typed(of, name, b)]
                a != b && has_typed(of, name, a) && has_typed(of, name, b);
            lemma_has_type(of, name, a);
            lemma_has_type(of, name, b);
            assert(types.len() != 1);
            lemma_listed(of, name, ty);
            let k = choose|k: int| 0 <= k < list.len() && (#[trigger] list[k]).0 == name;
            assert(list[k] == (name, types));
            let t = choose|t: int| 0 <= t < types.len() && types[t] == ty;
            assert(has_entry(split, list[k].0, list[k].1[t]));
        }
        if is_split_up(split)(columns[m]) {
            let s = choose|s: int| 0 <= s < split.len() && (#[trigger] split[s]).of@ == name;
            let k = choose|k: int|
                0 <= k <= list.len() && k < list.len() && (#[trigger] list[k]).0 == split[s].of@
                    && list[k].1.len() != 1;
            assert(list[k] == (name, types));
            let t = choose|t: int| 0 <= t < types.len() && types[t] == ty;
            lemma_several(of, name, t);
        }
    }
    lemma_same_filter(columns, is_split_up(split), clashing(of));
}

proof fn lemma_same_filter<A>(s: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|m: int| 0 <= m < s.len() ==> f(s[m]) == g(#[trigger] s[m]),
    ensures
        s.filter(f) == s.filter(g),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall|m: int| 0 <= m < rest.len() implies f(rest[m]) == g(#[trigger] rest[m]) by {
            assert(rest[m] == s[m]);
        }
        lemma_same_filter(rest, f, g);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// The name of a column of a table is listed.
proof fn lemma_listed(of: Seq<Seq<(Text, Type)>>, name: Text, ty: Type)
    requires
        has_typed(of, name, ty),
    ensures
        exists|k: int| 0 <= k < named_types(of).len() && (#[trigger] named_types(of)[k]).0 == name,
{
    let names = names_in(of, of.len());
    if !names.contains(name) {
        lemma_in_no_table(of, name, of.len());
        lemma_has_type(of, name, ty);
    }
    let k = choose|k: int| 0 <= k < names.len() && names[k] == name;
    assert(named_types(of)[k].0 == name);
}

// ------------------------------------------------------------------ the rows
/// A row of a leg as the module has it.
pub(in crate::kql) open spec fn reshaped(moved: Seq<(Text, Type)>, row: Record) -> Record {
    if moved.len() == 0 {
        row
    } else {
        retyped(moved, row)
    }
}

/// Of two records of the same names, one with each value as the element where it is a list of
/// one.
proof fn lemma_ones(a: Record, b: Record, name: Text)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).0 == b[i].0 && a[i].1 == one(b[i].1),
    ensures
        as_map(a).contains_key(name) == as_map(b).contains_key(name),
        as_map(a).contains_key(name) ==> as_map(a)[name] == one(as_map(b)[name]),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_as_map_last(a, name);
        lemma_as_map_last(b, name);
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i]).0 == y[i].0 && x[i].1
            == one(y[i].1) by {
            assert(x[i] == a[i] && y[i] == b[i]);
        }
        assert(a.last() == a[a.len() - 1] && b.last() == b[a.len() - 1]);
        lemma_ones(x, y, name);
    }
}

/// With its texts set, the module's row is the meaning's.
pub(in crate::kql) proof fn lemma_retyped_row(
    of: Seq<Seq<(Text, Type)>>,
    columns: Seq<(Text, Type)>,
    row: Record,
    kept: Seq<Kept>,
)
    requires
        in_order(row),
        forall|name: Text| #[trigger]
            clashes(of, name) ==> forall|ty: Type|
                union_name(of, name, ty) == #[trigger] plain_of(name, ty),
        forall|i: int|
            0 <= i < kept.len() ==> (#[trigger] kept[i]).is_text && kept[i].of == kept[i].name
                && !kept[i].name.contains('.'),
    ensures
        ({
            let x = reshaped(columns.filter(clashing(of)), row);
            let y = with_types_named(of, columns, row);
            &&& in_order(x)
            &&& same_but_nulls(as_kql_has(kept, x), as_kql_has(kept, y))
        }),
{
    let moved = columns.filter(clashing(of));
    let x = reshaped(moved, row);
    let y = with_types_named(of, columns, row);
    let some = exists|m: int| 0 <= m < columns.len() && clashes(of, (#[trigger] columns[m]).0);
    broadcast use vstd::seq_lib::group_filter_ensures;

    assert(some <==> moved.len() > 0) by {
        if some {
            let m = choose|m: int| 0 <= m < columns.len() && clashes(of, (#[trigger] columns[m]).0);
            assert(clashing(of)(columns[m]));
            assert(moved.contains(columns[m]));
        }
        if moved.len() > 0 {
            assert(clashing(of)(moved[0]));
            assert(columns.contains(moved[0])) by {
                columns.lemma_filter_contains_rev(clashing(of), moved[0]);
            }
        }
    }
    assert(in_order(x) && forall|c: Text|
        #![trigger as_map(x).contains_key(c)]
        as_map(x).contains_key(c) == as_map(y).contains_key(c) && (as_map(x).contains_key(c)
            ==> as_map(x)[c] == as_map(y)[c] || as_map(x)[c] == one(as_map(y)[c]))) by {
        if moved.len() > 0 {
            let stays = |c: (Text, Value)| !(has_column(columns, c.0) && clashes(of, c.0));
            let left = |c: (Text, Value)| !names_of(moved).contains(c.0);
            assert forall|c: (Text, Value)| #[trigger] stays(c) == left(c) by {
                lemma_moved_names(of, columns, c.0);
            }
            assert(stays =~= left);
            let below = row.filter(left);
            let a = Seq::new(
                moved.len(),
                |m: int|
                    (plain_of(moved[m].0, moved[m].1), one(column(Value::Map(row), moved[m].0))),
            );
            let b = moved.map_values(
                |c: (Text, Type)| (union_name(of, c.0, c.1), column(Value::Map(row), c.0)),
            );
            assert forall|m: int| 0 <= m < a.len() implies (#[trigger] a[m]).0 == b[m].0 && a[m].1
                == one(b[m].1) by {
                assert(clashing(of)(moved[m]));
                assert(union_name(of, moved[m].0, moved[m].1) == plain_of(moved[m].0, moved[m].1));
            }
            lemma_filter_in_order(row, left);
            lemma_over_in_order(below, a);
            lemma_over_map(below, a);
            lemma_over_map(below, b);
            assert(x == over(below, a));
            assert(y == over(below, b));
            assert forall|c: Text|
                #![trigger as_map(x).contains_key(c)]
                as_map(x).contains_key(c) == as_map(y).contains_key(c) && (as_map(x).contains_key(c)
                    ==> as_map(x)[c] == as_map(y)[c] || as_map(x)[c] == one(as_map(y)[c])) by {
                lemma_ones(a, b, c);
            }
        }
    }
    assert(in_order(y)) by {
        if some {
            let stays = |c: (Text, Value)| !(has_column(columns, c.0) && clashes(of, c.0));
            let b = columns.filter(|c: (Text, Type)| clashes(of, c.0)).map_values(
                |c: (Text, Type)| (union_name(of, c.0, c.1), column(Value::Map(row), c.0)),
            );
            lemma_filter_in_order(row, stays);
            lemma_over_in_order(row.filter(stays), b);
        }
    }
    let set = set_of(kept, x);
    assert(set =~= set_of(kept, y)) by {
        assert forall|k: int| 0 <= k < kept.len() implies kept_value(#[trigger] kept[k], x)
            == kept_value(kept[k], y) by {
            let c = kept[k].name;
            lemma_held(x, c);
            lemma_held(y, c);
            assert(as_map(x).contains_key(c) == as_map(y).contains_key(c));
            if as_map(x).contains_key(c) {
                lemma_one_twice(as_map(y)[c]);
            }
        }
    }
    let (a, b) = (over(x, set), over(y, set));
    lemma_over_in_order(x, set);
    lemma_over_map(x, set);
    lemma_over_map(y, set);
    assert forall|c: Text| #[trigger] as_map(a).contains_key(c) implies as_map(b).contains_key(c)
        && (as_map(a)[c] == as_map(b)[c] || as_map(a)[c] == one(as_map(b)[c])) by {
        if !as_map(set).contains_key(c) {
            assert(as_map(x).contains_key(c));
        }
    }
    assert forall|c: Text| #[trigger] as_map(b).contains_key(c) implies as_map(a).contains_key(
        c,
    ) by {
        if !as_map(set).contains_key(c) {
            assert(as_map(y).contains_key(c));
            assert(as_map(x).contains_key(c));
        }
    }
}

proof fn lemma_moved_names(of: Seq<Seq<(Text, Type)>>, columns: Seq<(Text, Type)>, name: Text)
    ensures
        names_of(columns.filter(clashing(of))).contains(name) <==> has_column(columns, name)
            && clashes(of, name),
{
    let moved = columns.filter(clashing(of));
    broadcast use vstd::seq_lib::group_filter_ensures;

    if names_of(moved).contains(name) {
        let k = choose|k: int| 0 <= k < names_of(moved).len() && names_of(moved)[k] == name;
        assert(clashing(of)(moved[k]));
        columns.lemma_filter_contains_rev(clashing(of), moved[k]);
        let m = choose|m: int| 0 <= m < columns.len() && columns[m] == moved[k];
        assert(columns[m].0 == name);
    }
    if has_column(columns, name) && clashes(of, name) {
        let m = choose|m: int| 0 <= m < columns.len() && (#[trigger] columns[m]).0 == name;
        assert(clashing(of)(columns[m]));
        assert(moved.contains(columns[m]));
        let k = choose|k: int| 0 <= k < moved.len() && moved[k] == columns[m];
        assert(names_of(moved)[k] == name);
    }
}

// ------------------------------------------------------------------ what is made
/// Whether a plan is that of the leg with this number: its table's, and where that has columns
/// of several types, the `map` that renames them.
pub(in crate::kql) open spec fn is_leg(
    input: formal::Json,
    of: Seq<Seq<(Text, Type)>>,
    i: int,
    r: formal::Json,
) -> bool {
    let moved = of[i].filter(clashing(of));
    if moved.len() == 0 {
        r == input
    } else {
        exists|set: Seq<(String, Term)>, gone: Seq<String>|
            #![trigger each_pair(set), each(gone)]
            sets_moved(set, moved) && gone.map_values(|n: String| n@) == names_of(moved) && is_node(
                r,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(set)), ("drop"@, each(gone))],
            )
    }
}

/// Whether a plan is the `union` of those of the legs.
pub(in crate::kql) open spec fn is_legs(j: formal::Json, of: Seq<Table>, parts: Seq<Plan>) -> bool {
    &&& is_node(j, "union"@, seq![("inputs"@, each(parts))])
    &&& parts.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> is_leg(
            of[i].plan.formal(),
            columns_seen(of),
            i,
            (#[trigger] parts[i]).formal(),
        )
}

/// Whether a table is the `union` of some others whose names have several types.
pub(in crate::kql) open spec fn is_retyped(
    names: BTreeSet<String>,
    of: Seq<Table>,
    r: Table,
) -> bool {
    &&& known(r.columns@) == union_columns(columns_seen(of), false) || !untaken(
        named_types(columns_seen(of)),
    )
    &&& r.open == exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).open
    &&& r.order@.len() == 0
    &&& r.copies.keeps_none()
    &&& typed_split(r.split@)
    &&& all_bare(of) && of.len() > 1 ==> exists|j: formal::Json, parts: Seq<Plan>|
        #![trigger puts_texts(names, j, known(r.columns@), r.plan.formal()), is_legs(j, of, parts)]
        puts_texts(names, j, known(r.columns@), r.plan.formal()) && is_legs(j, of, parts)
}

pub(in crate::kql) proof fn lemma_flat_columns(of: Seq<Seq<(Text, Type)>>)
    ensures
        untaken(named_types(of)) ==> union_columns(of, false) == flat(
            named_types(of),
            named_types(of).len(),
        ),
{
    if untaken(named_types(of)) {
        lemma_typed_columns(of);
    }
}

} // verus!
