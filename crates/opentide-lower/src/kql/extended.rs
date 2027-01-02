//! `extend` (#5243): the lowering of a stage that gives a table new columns makes the rows
//! that KQL's meaning allows, and the columns that KQL says the table has after it.
//!
//! What is covered is an item that names its column and gives it a value, `a = b + 1`, none
//! of which may be the column itself ([`may_be_column`]): one set to itself is not set at
//! all, so that a list of one in it stays a list.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::env::{Fate, Scope, Site, Stop, Table as Tuples, Tuple, as_map, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{self, staying};
use opentide_semantics::value::{Record, Text, Value, in_order, one, over, with};
use vstd::prelude::*;

use super::Kql;
use super::frame::{covered, goes_on, had_room, known, means_term, ready, walks_terms};
use super::looked_up::{is_if_exists, text_written};
use super::meaning::tables::named::{
    first_names, gives_many, item_row, items_at, items_of, made_at, made_names, made_rows,
    put_items, refuses_items,
};
use super::meaning::tables::rows::{picks, row_by_row, set_column, then};
use super::meaning::tables::shapes::{columns_typed, item_types, set_columns, shape_step};
use super::meaning::tables::{at_row, on_row, step};
use super::meaning::values::asks;
use super::meaning::{self, Asked, Tabled, found, kept_as, type_of};
use super::scalar::Row;
use super::sourced::lemma_map_read;
use super::staged::{
    after_stage, all_apart, all_fit, at_work, bare_rows, carries, fits_row, gives, gives_so,
    lemma_asked_at, reads_table, runs, sees, stands, stood, walks_stage,
};
use super::tree::{Argument, Call, Does, Expr, Gives, Item, Says, Stage, Stands};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::told::applied::{lemma_with_in_order, lemma_with_map};
use crate::told::outcomes::{self, Comes, comes, worth_any};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};
use crate::told::{alike, lemma_all_stay, lemma_each};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what is covered
/// Whether the lowering of an expression may be no more than the column of this name, by
/// how it is written: the name itself, one that a `let` or a function stands for, or a call
/// that is given it.
pub(in crate::kql) open spec fn may_be_column(e: Expr, name: Text) -> bool
    decreases e,
{
    match e.says {
        Says::Name(n) => !(n.stands is Nothing) || n.text@ == name,
        Says::Plus(of) => may_be_column(*of, name),
        // One of two values is neither of them.
        Says::Call(c) => !is_choice(c) && {
            ||| !(c.stands is Nothing)
            ||| is_if_exists(c.name@) && !names_another(c, name)
            ||| exists|i: int|
                0 <= i < c.args@.len() && !(i == 0 && is_if_exists(c.name@))
                    && match #[trigger] c.args@[i] {
                    Argument::Of(a) => may_be_column(a, name),
                    _ => true,
                }
        },
        Says::Literal(_)
        | Says::Dynamic(_)
        | Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Among(..)
        | Says::Between(..)
        | Says::Chain(..)
        | Says::Minus(_)
        | Says::Member(..)
        | Says::Index(..) => false,
        _ => true,
    }
}

/// Whether a call is `iff(a, x, y)` or `case(a, x, …, y)`.
pub(in crate::kql) open spec fn is_choice(c: Call) -> bool {
    &&& c.stands is Nothing
    &&& (c.name@ == "iff"@ || c.name@ == "iif"@) && c.args@.len() == 3 || c.name@ == "case"@
        && c.args@.len() >= 3 && c.args@.len() % 2 == 1
}

/// Whether the column that `column_ifexists` asks for has another name than this.
pub(in crate::kql) open spec fn names_another(c: Call, name: Text) -> bool {
    &&& c.args@.len() > 0
    &&& text_written(c.args@[0]) matches Some(asked) && doubled(asked) != name
}

/// The column that an item names, or is.
pub(in crate::kql) open spec fn item_name(it: Item) -> Text {
    match it.gives {
        Gives::Named(name, _) => name@,
        Gives::Unnamed(e) => match e.says {
            Says::Name(n) => n.text@,
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// The value that it gives it.
pub(in crate::kql) open spec fn item_value(it: Item) -> Expr {
    match it.gives {
        Gives::Named(_, Some(e)) => e,
        Gives::Unnamed(e) => e,
        _ => arbitrary(),
    }
}

/// The values of some items.
pub(in crate::kql) open spec fn values_in(of: Seq<Item>) -> Seq<Expr> {
    of.map_values(|it: Item| item_value(it))
}

/// Whether an item names a column and gives it a value that is not the column itself.
pub(in crate::kql) open spec fn is_new(it: Item) -> bool {
    it.gives matches Gives::Named(name, Some(e)) && !may_be_column(e, name@)
}

/// Whether each of some items is such a one, no two of one name.
pub(in crate::kql) open spec fn all_new(of: Seq<Item>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> is_new(#[trigger] of[i])
    &&& forall|i: int, j: int|
        0 <= i < j < of.len() ==> item_name(#[trigger] of[i]) != item_name(#[trigger] of[j])
}

/// Whether an item is a column by its name alone, one of the rows'.
pub(in crate::kql) open spec fn is_plain(it: Item) -> bool {
    it.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n) && n.stands is Nothing
}

/// Whether each of some items is a column or names a new one, no two of one name.
pub(in crate::kql) open spec fn all_own(of: Seq<Item>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> is_own(#[trigger] of[i])
    &&& forall|i: int, j: int|
        0 <= i < j < of.len() ==> item_name(#[trigger] of[i]) != item_name(#[trigger] of[j])
}

/// Whether an item is one of the two.
pub(in crate::kql) open spec fn is_own(it: Item) -> bool {
    is_new(it) || is_plain(it)
}

/// Whether an item names a column and gives it a value, be it the column itself.
pub(in crate::kql) open spec fn is_given(it: Item) -> bool {
    it.gives matches Gives::Named(_, Some(_))
}

/// Whether each of some items is such a one, no two of one name.
pub(in crate::kql) open spec fn all_given(of: Seq<Item>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> is_given(#[trigger] of[i])
    &&& forall|i: int, j: int|
        0 <= i < j < of.len() ==> item_name(#[trigger] of[i]) != item_name(#[trigger] of[j])
}

/// Whether an item names a column, or is one by its name alone.
pub(in crate::kql) open spec fn all_told(of: Seq<Item>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_given(#[trigger] of[i]) || is_plain(of[i])
}

pub(in crate::kql) proof fn lemma_own_is_told(of: Seq<Item>)
    requires
        all_own(of),
    ensures
        all_told(of),
{
    assert forall|i: int| 0 <= i < of.len() implies is_given(#[trigger] of[i]) || is_plain(
        of[i],
    ) by {
        assert(is_own(of[i]));
    }
}

pub(in crate::kql) proof fn lemma_new_is_given(of: Seq<Item>)
    requires
        all_new(of),
    ensures
        all_given(of),
{
    assert forall|i: int| 0 <= i < of.len() implies is_given(#[trigger] of[i]) by {
        assert(is_new(of[i]));
    }
}

/// Whether a module has the name of each as it is: none begins with `$`.
pub(in crate::kql) open spec fn names_plain(of: Seq<Item>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> doubled(item_name(#[trigger] of[k])) == item_name(of[k])
}

/// Whether what an expression comes to is always there.
pub(in crate::kql) open spec fn always_there(may: Comes) -> bool {
    forall|v: Value| #[trigger] may(Ok(v)) ==> !(one(v) is Missing)
}

/// Whether the values of some items are covered at a row, `here`, each of the type that it
/// has by the columns alone, `shape`, and a `string` always there.
pub(in crate::kql) open spec fn covers_items(here: Asked, shape: Asked, of: Seq<Item>) -> bool {
    forall|k: int|
        0 <= k < of.len() ==> {
            let e = item_value(#[trigger] of[k]);
            &&& covered(here, e)
            &&& type_of(here, e) == type_of(shape, e)
            &&& type_of(shape, e) == Type::Str ==> always_there(meaning::value(here, e))
        }
}

/// Whether the proof covers an `extend` over the rows of a table: over each that may come,
/// and over some row at all, for a table may be empty and the walk is the same.
pub(in crate::kql) open spec fn covers_extend(q: Asked, t: Tabled, of: Seq<Item>) -> bool {
    let shape = on_row(q, t, Seq::empty());
    &&& all_new(of)
    &&& names_plain(of)
    &&& exists|rows: Seq<Record>|
        rows.len() > 0 && all_fit(q, t, rows) && #[trigger] covers_items(
            at_row(q, t, rows, 0),
            shape,
            of,
        )
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> #[trigger] covers_items(
            at_row(q, t, rows, i),
            shape,
            of,
        )
}

/// What the walk of an `extend` with these items promises, as any stage that has them.
pub(in crate::kql) open spec fn walks_extend(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Item>,
) -> bool {
    forall|s: Stage|
        (s.is matches Does::Extend(items) && items@ == of) ==> #[trigger] walks_stage(
            before,
            from,
            after,
            to,
            s,
        )
}

// ------------------------------------------------------------------ the columns
/// Whose names the columns have, and their types.
pub(in crate::kql) proof fn lemma_named_so(
    q: Asked,
    t: Tabled,
    s: Stage,
    counted: Seq<(Text, Type)>,
    n: nat,
)
    requires
        s.is is Extend || s.is is Project,
        all_told(items_of(s)),
        n <= items_of(s).len(),
    ensures
        ({
            let (items, names) = (items_of(s), first_names(t.columns, counted, items_of(s), n));
            let (types, shape) = (item_types(q, t, s, n), on_row(q, t, Seq::empty()));
            &&& names.len() == n && types.len() == n
            &&& forall|k: int| 0 <= k < n ==> #[trigger] names[k] == item_name(items[k])
            &&& forall|k: int|
                0 <= k < n ==> #[trigger] types[k] == type_of(shape, item_value(items[k]))
        }),
    decreases n,
{
    if n > 0 {
        lemma_named_so(q, t, s, counted, (n - 1) as nat);
        assert(is_given(items_of(s)[n - 1]) || is_plain(items_of(s)[n - 1]));
    }
}

/// Kusto takes such items, and each gives one column.
pub(in crate::kql) proof fn lemma_taken(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Extend,
        all_given(items_of(s)),
    ensures
        !refuses_items(t.columns, s),
        !gives_many(s),
{
    let items = items_of(s);
    lemma_named_so(q, t, s, t.columns, items.len());
    let names = made_names(t.columns, s);
    assert forall|k: int| 0 <= k < items.len() implies is_given(#[trigger] items[k]) by {}
    assert forall|j: int, k: int| 0 <= j < k < names.len() implies #[trigger] names[j]
        != #[trigger] names[k] by {
        assert(item_name(items[j]) != item_name(items[k]));
    }
}

/// What a name finds once a column is set.
pub(in crate::kql) proof fn lemma_found_set(
    columns: Seq<(Text, Type)>,
    name: Text,
    ty: Type,
    c: Text,
)
    ensures
        found(set_column(columns, name, ty), c) == if c == name {
            Some(ty)
        } else {
            found(columns, c)
        },
{
    let put = |c: (Text, Type)|
        if c.0 == name {
            (name, ty)
        } else {
            c
        };
    if exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name {
        lemma_found_put(columns, put, name, ty, c);
        assert(set_column(columns, name, ty) =~= columns.map_values(put));
    } else {
        lemma_found_pushed(columns, name, ty, c);
    }
}

proof fn lemma_found_put(
    columns: Seq<(Text, Type)>,
    put: spec_fn((Text, Type)) -> (Text, Type),
    name: Text,
    ty: Type,
    c: Text,
)
    requires
        forall|one: (Text, Type)| #[trigger]
            put(one) == if one.0 == name {
                (name, ty)
            } else {
                one
            },
    ensures
        c != name ==> found(columns.map_values(put), c) == found(columns, c),
        c == name && (exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name)
            ==> found(columns.map_values(put), c) == Some(ty),
    decreases columns.len(),
{
    if columns.len() > 0 {
        let rest = columns.drop_first();
        lemma_found_put(rest, put, name, ty, c);
        assert(columns.map_values(put).drop_first() =~= rest.map_values(put));
        if c == name && columns[0].0 != name && (exists|i: int|
            0 <= i < columns.len() && (#[trigger] columns[i]).0 == name) {
            let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
            assert(rest[i - 1] == columns[i]);
        }
    }
}

proof fn lemma_found_pushed(columns: Seq<(Text, Type)>, name: Text, ty: Type, c: Text)
    requires
        !(exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name),
    ensures
        found(columns.push((name, ty)), c) == if c == name {
            Some(ty)
        } else {
            found(columns, c)
        },
    decreases columns.len(),
{
    let all = columns.push((name, ty));
    if columns.len() > 0 {
        let rest = columns.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0 != name by {
            assert(rest[i] == columns[i + 1]);
        }
        lemma_found_pushed(rest, name, ty, c);
        assert(all.drop_first() =~= rest.push((name, ty)));
        assert(columns[0].0 != name);
        assert(all[0] == columns[0]);
    } else {
        assert(all[0] == (name, ty));
        assert(all.drop_first() =~= Seq::empty());
        assert(found(Seq::empty(), c) is None);
    }
}

// ------------------------------------------------------------------ the rows
/// A row that has its texts has them once one more column is set, to a text where it is a
/// `string`.
pub(in crate::kql) proof fn lemma_set_fits(
    q: Asked,
    t: Tabled,
    u: Tabled,
    row: Record,
    name: Text,
    ty: Type,
    v: Value,
)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        u.stored == t.stored,
        u.columns == set_column(t.columns, name, ty),
        doubled(name) == name,
        ty == Type::Str ==> !(one(v) is Missing),
    ensures
        fits_row(q, u, with(row, name, v)),
{
    let made = with(row, name, v);
    lemma_with_in_order(row, name, v);
    lemma_with_map(row, name, v);
    assert forall|c: Text| #[trigger]
        found(u.columns, c) == Some(Type::Str) && q.names.contains(c) implies as_map(
        made,
    ).contains_key(kept_as(u.stored, c)) && !(one(
        as_map(made)[kept_as(u.stored, c)],
    ) is Missing) by {
        lemma_found_set(t.columns, name, ty, c);
        if c != name {
            assert(found(t.columns, c) == Some(Type::Str));
            assert(doubled(c) != name) by {
                if doubled(c) == name && c.len() > 0 && c[0] == '$' {
                    assert(name[0] == '$');
                    assert(doubled(name).len() == name.len() + 1);
                }
            }
        }
    }
}

/// A row with its first `n` items set is the row with those columns over it, and has its
/// texts.
proof fn lemma_put_so(
    q: Asked,
    t: Tabled,
    row: Record,
    names: Seq<Text>,
    types: Seq<Type>,
    vs: Seq<Fate<Value>>,
    values: Seq<Value>,
    n: nat,
)
    requires
        fits_row(q, t, row),
        t.stored == Map::<Text, Text>::empty(),
        n <= names.len(),
        names.len() == types.len() == vs.len() == values.len(),
        forall|k: int| 0 <= k < names.len() ==> doubled(#[trigger] names[k]) == names[k],
        forall|k: int| 0 <= k < vs.len() ==> #[trigger] vs[k] == Ok::<Value, Stop>(values[k]),
        forall|k: int|
            0 <= k < names.len() && #[trigger] types[k] == Type::Str ==> !(one(
                values[k],
            ) is Missing),
    ensures
        put_items(t.stored, row, names, vs, n) == over(
            row,
            Seq::new(n, |k: int| (names[k], values[k])),
        ),
        fits_row(
            q,
            Tabled { columns: set_columns(t.columns, columns_typed(names, types), n), ..t },
            put_items(t.stored, row, names, vs, n),
        ),
    decreases n,
{
    let all = Seq::new(n, |k: int| (names[k], values[k]));
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_put_so(q, t, row, names, types, vs, values, m);
        assert(all.drop_last() =~= Seq::new(m, |k: int| (names[k], values[k])));
        let more = columns_typed(names, types);
        assert(more[m as int] == (names[m as int], types[m as int]));
        assert(vs[m as int] == Ok::<Value, Stop>(values[m as int]));
        lemma_set_fits(
            q,
            Tabled { columns: set_columns(t.columns, more, m), ..t },
            Tabled { columns: set_columns(t.columns, more, n), ..t },
            put_items(t.stored, row, names, vs, m),
            names[m as int],
            types[m as int],
            values[m as int],
        );
    } else {
        assert(all =~= Seq::empty());
    }
}

/// Some rows without what stands behind each, or their stop.
pub(in crate::kql) open spec fn bared(of: Fate<Tuples>) -> Fate<Seq<Record>> {
    match of {
        Ok(rows) => Ok(bare_rows(rows)),
        Err(stop) => Err(stop),
    }
}

/// The rows that some places give, one after the other, without what stands behind each;
/// and each is one that some place gives.
pub(in crate::kql) proof fn lemma_bare_each(
    n: nat,
    f: spec_fn(int) -> Fate<Tuples>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    good: spec_fn(Record) -> bool,
)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] g(i)) == bared(f(i)),
        forall|i: int|
            0 <= i < n ==> ((#[trigger] g(i)) matches Ok(rows) ==> forall|j: int|
                0 <= j < rows.len() ==> good(#[trigger] rows[j])),
    ensures
        each_row(n, g) == bared(each_row(n, f)),
        each_row(n, g) matches Ok(rows) ==> forall|j: int|
            0 <= j < rows.len() ==> good(#[trigger] rows[j]),
    decreases n,
{
    if n == 0 {
        assert(bare_rows(Seq::empty()) =~= Seq::<Record>::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_bare_each(m, f, g, good);
        assert(g(m as int) == g(n - 1));
        if let (Ok(done), Ok(more)) = (each_row(m, f), f(n - 1)) {
            assert(bare_rows(done + more) =~= bare_rows(done) + bare_rows(more));
        }
    }
}

/// Whether the terms of a `map` are those made of some items, each under its name.
pub(in crate::kql) open spec fn reads_so(
    sets: Seq<(Text, means_as::Term)>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
) -> bool {
    &&& sets.len() == of.len()
    &&& made.len() == of.len()
    &&& forall|k: int|
        0 <= k < sets.len() ==> (#[trigger] sets[k]).0 == item_name(of[k]) && says_term(
            made[k].0.formal(),
            sets[k].1,
        )
}

/// Whether each term made means what its item does, at a place.
pub(in crate::kql) open spec fn all_mean(
    made: Seq<(Term, Type)>,
    one: Asked,
    w: World,
    here: Scope,
    of: Seq<Item>,
) -> bool {
    forall|k: int|
        0 <= k < made.len() ==> means_term(#[trigger] made[k], one, w, here, item_value(of[k]))
}

/// What a term gives where it stands in a `map` is what its item may come to.
pub(in crate::kql) proof fn lemma_one_fate(
    made: (Term, Type),
    x: means_as::Term,
    e: Expr,
    one: Asked,
    w: World,
    here: Scope,
    k: nat,
)
    requires
        says_term(made.0.formal(), x),
        means_term(made, one, w, here, e),
    ensures
        meaning::value(one, e)(term(w, x, here.part(k))),
{
    let may = meaning::value(one, e);
    assert(worth_any(w, made.0, here, may));
    assert(comes(w, x, here, may));
    reveal(outcomes::comes);
    assert(alike(here.part(k), here));
}

/// What the terms of a `map` give at a row is what the stage's items may come to there.
proof fn lemma_items_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    of: Seq<Record>,
    i: int,
    here: Scope,
)
    requires
        s.is is Extend,
        all_new(items_of(s)),
        reads_so(sets, items_of(s), made),
        all_mean(made, at_row(q, t, of, i), w, here, items_of(s)),
    ensures
        items_at(q, t, s, of, i, set_fates(w, sets, here)),
        forall|k: int|
            0 <= k < sets.len() ==> meaning::value(at_row(q, t, of, i), item_value(items_of(s)[k]))(
                #[trigger] set_fates(w, sets, here)[k],
            ),
{
    let items = items_of(s);
    let one = at_row(q, t, of, i);
    let vs = set_fates(w, sets, here);
    assert forall|k: int| 0 <= k < items.len() implies {
        &&& meaning::value(one, item_value(items[k]))(#[trigger] vs[k])
        &&& items[k].gives matches Gives::Named(_, Some(e)) && e == item_value(items[k])
    } by {
        assert(sets[k].0 == item_name(items[k]));
        assert(is_new(items[k]));
        assert(means_term(made[k], one, w, here, item_value(items[k])));
        lemma_one_fate(made[k], sets[k].1, item_value(items[k]), one, w, here, k as nat);
    }
}

/// A `map` that names no column to keep or to drop leaves the row as it is.
pub(in crate::kql) proof fn lemma_stays(
    row: Record,
    keep: Option<means_as::Naming>,
    drop: means_as::Naming,
)
    requires
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(row, keep, drop) == row,
{
    let stays = |c: (Text, Value)|
        !nodes::names_it(drop, c.0) && match keep {
            Some(of) => nodes::names_it(of, c.0),
            None => true,
        };
    assert forall|j: int| 0 <= j < row.len() implies stays(#[trigger] row[j]) by {
        assert(!drop.names.contains(row[j].0));
    }
    lemma_all_stay(row, stays);
}

/// The row with what its items came to is what the stage makes of it, and has its texts.
pub(in crate::kql) proof fn lemma_row_made(
    q: Asked,
    t: Tabled,
    s: Stage,
    one: Asked,
    row: Record,
    sets: Seq<(Text, means_as::Term)>,
    vs: Seq<Fate<Value>>,
    values: Seq<Value>,
)
    requires
        s.is is Extend,
        all_given(items_of(s)),
        names_plain(items_of(s)),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        covers_items(one, on_row(q, t, Seq::empty()), items_of(s)),
        sets.len() == items_of(s).len(),
        vs.len() == sets.len(),
        forall|k: int| 0 <= k < sets.len() ==> (#[trigger] sets[k]).0 == item_name(items_of(s)[k]),
        forall|k: int|
            0 <= k < vs.len() ==> meaning::value(one, item_value(items_of(s)[k]))(#[trigger] vs[k]),
        outcomes::in_order(vs) == Ok::<Seq<Value>, Stop>(values),
    ensures
        ({
            let put = over(row, Seq::new(sets.len(), |k: int| (sets[k].0, values[k])));
            &&& item_row(t, s, row, vs) == Ok::<Seq<Record>, Stop>(seq![put])
            &&& fits_row(q, after_stage(q, t, s), put)
        }),
{
    let items = items_of(s);
    let n = items.len();
    let names = made_names(t.columns, s);
    let types = item_types(q, t, s, n);
    lemma_named_so(q, t, s, t.columns, n);
    let at = |k: int| vs[k];
    lemma_each(vs.len(), at);
    assert(outcomes::in_order(vs) == opentide_semantics::env::each(vs.len(), at));
    assert forall|k: int| 0 <= k < vs.len() implies #[trigger] vs[k] == Ok::<Value, Stop>(
        values[k],
    ) by {
        assert(at(k) == Ok::<Value, Stop>(values[k]));
    }
    assert forall|k: int| 0 <= k < names.len() && #[trigger] types[k] == Type::Str implies !(
    opentide_semantics::value::one(values[k]) is Missing) by {
        let e = item_value(items[k]);
        assert(always_there(meaning::value(one, e)));
        assert(meaning::value(one, e)(vs[k]));
    }
    assert forall|k: int| 0 <= k < names.len() implies doubled(#[trigger] names[k]) == names[k] by {
        assert(doubled(item_name(items[k])) == item_name(items[k]));
    }
    lemma_put_so(q, t, row, names, types, vs, values, n);
    assert(Seq::new(sets.len(), |k: int| (sets[k].0, values[k])) =~= Seq::new(
        n,
        |k: int| (names[k], values[k]),
    ));
    lemma_taken(q, t, s);
    assert(after_stage(q, t, s).columns == set_columns(t.columns, columns_typed(names, types), n));
}

/// What a `map` of a stage's items gives of one row is what the stage does.
proof fn lemma_one_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    keep: Option<means_as::Naming>,
    drop: means_as::Naming,
    rows: Tuples,
    i: int,
    here: Scope,
)
    requires
        s.is is Extend,
        all_new(items_of(s)),
        names_plain(items_of(s)),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < rows.len(),
        fits_row(q, t, rows[i].row),
        covers_items(at_row(q, t, bare_rows(rows), i), on_row(q, t, Seq::empty()), items_of(s)),
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
        reads_so(sets, items_of(s), made),
        all_mean(made, at_row(q, t, bare_rows(rows), i), w, here, items_of(s)),
    ensures
        made_at(q, t, s, bare_rows(rows))(i, bared(mapped(w, sets, keep, drop, rows[i], here))),
        bared(mapped(w, sets, keep, drop, rows[i], here)) matches Ok(more) ==> forall|j: int|
            0 <= j < more.len() ==> fits_row(q, after_stage(q, t, s), #[trigger] more[j]),
{
    lemma_new_is_given(items_of(s));
    let of = bare_rows(rows);
    let row = rows[i].row;
    assert(of[i] == row);
    let vs = set_fates(w, sets, here);
    lemma_items_at(q, t, s, made, w, sets, of, i, here);
    let g = bared(mapped(w, sets, keep, drop, rows[i], here));
    if let Ok(values) = outcomes::in_order(vs) {
        lemma_row_made(q, t, s, at_row(q, t, of, i), row, sets, vs, values);
        lemma_stays(row, keep, drop);
        assert(g->Ok_0 =~= seq![set_on(row, sets, keep, drop, values)]);
    }
    assert(g == item_row(t, s, of[i], vs));
    assert(made_at(q, t, s, of)(i, g)) by {
        assert(items_at(q, t, s, of, i, vs) && g == item_row(t, s, of[i], vs));
    }
}

/// Rows that are made one by one as the stage does are what it allows of them.
pub(in crate::kql) proof fn lemma_rows_allowed(
    q: Asked,
    t: Tabled,
    s: Stage,
    of: Seq<Record>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        s.is is Extend,
        all_given(items_of(s)),
        (t.may)(Ok(of)),
        forall|i: int| 0 <= i < of.len() ==> made_at(q, t, s, of)(i, #[trigger] pick(i)),
    ensures
        (after_stage(q, t, s).may)(each_row(of.len(), pick)),
{
    let g = each_row(of.len(), pick);
    lemma_taken(q, t, s);
    assert(after_stage(q, t, s).may == then(t.may, made_rows(q, t, s)));
    let one = made_at(q, t, s, of);
    assert(picks(of.len(), one, pick, g));
    assert(row_by_row(of.len(), one)(g));
    assert(made_rows(q, t, s)(of)(g));
    assert((t.may)(Ok::<Seq<Record>, Stop>(of)));
}

/// A stop of the rows before it is the stage's.
pub(in crate::kql) proof fn lemma_stop_allowed(q: Asked, t: Tabled, s: Stage, stop: Stop)
    requires
        s.is is Extend,
        all_given(items_of(s)),
        (t.may)(Err(stop)),
    ensures
        (after_stage(q, t, s).may)(Err(stop)),
{
    lemma_taken(q, t, s);
    assert(after_stage(q, t, s).may == then(t.may, made_rows(q, t, s)));
    assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
}

/// A `map` whose terms come to what a stage's items mean gives what the stage allows, at one
/// place.
proof fn lemma_extend_here(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Extend,
        covers_extend(q, t, items_of(s)),
        t.stored == Map::<Text, Text>::empty(),
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& reads_so(set, items_of(s), made)
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> all_mean(
                    made,
                    at_row(q, t, bare_rows(rows), i),
                    w,
                    at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                    items_of(s),
                )
        },
    ensures
        gives_so(q, after_stage(q, t, s), w, p, at),
{
    lemma_new_is_given(items_of(s));
    let u = after_stage(q, t, s);
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                lemma_stop_allowed(q, t, s, stop);
            },
            Ok(rows) => {
                let of = bare_rows(rows);
                let f = |i: int|
                    mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
                let pick = |i: int| bared(f(i));
                let good = |row: Record| fits_row(q, u, row);
                assert forall|i: int| 0 <= i < rows.len() implies made_at(q, t, s, of)(
                    i,
                    #[trigger] pick(i),
                ) && (pick(i) matches Ok(more) ==> forall|j: int|
                    0 <= j < more.len() ==> good(#[trigger] more[j])) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(fits_row(q, t, of[i]));
                    assert(covers_items(
                        at_row(q, t, of, i),
                        on_row(q, t, Seq::empty()),
                        items_of(s),
                    ));
                    lemma_one_row(q, t, s, made, w, set, keep, drop, rows, i, here);
                }
                lemma_bare_each(rows.len(), f, pick, good);
                lemma_rows_allowed(q, t, s, of, pick);
                if let Ok(all) = each_row(of.len(), pick) {
                    assert forall|j: int| 0 <= j < all.len() implies fits_row(
                        q,
                        u,
                        #[trigger] all[j],
                    ) by {
                        assert(good(all[j]));
                    }
                }
            },
        }
    }
}

/// What the walk of covered items promises, where it had room.
pub(in crate::kql) proof fn lemma_all_mean(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    one: Asked,
    shape: Asked,
    w: World,
    here: Scope,
)
    requires
        walks_terms(k, row0, after, row1, values_in(items), made),
        super::frame::asked(k, row0, one),
        asks(one, w, here),
        covers_items(one, shape, items),
    ensures
        goes_with(unbound(one), k, after),
        row1 == row0,
        ready(one, w, k, after) ==> all_mean(made, one, w, here, items),
{
    let of = values_in(items);
    assert forall|m: int| 0 <= m < of.len() implies covered(one, #[trigger] of[m]) by {
        assert(of[m] == item_value(items[m]));
    }
    if ready(one, w, k, after) {
        assert forall|n: int| 0 <= n < made.len() implies means_term(
            #[trigger] made[n],
            one,
            w,
            here,
            item_value(items[n]),
        ) by {
            assert(of[n] == item_value(items[n]));
        }
    }
}

/// The `map` of these terms without what a `map` drops.
pub(in crate::kql) open spec fn without_drop(p: means_as::Plan) -> means_as::Plan {
    match p {
        means_as::Plan::Map { input, set, .. } => means_as::Plan::Map {
            input,
            set,
            keep: None,
            drop: means_as::Naming { names: Seq::empty(), like: Seq::empty() },
        },
        _ => p,
    }
}

/// Of each row that the plan before gives, the terms of covered items mean the items, and the
/// row is in the order of its names.
#[verifier::spinoff_prover]
proof fn lemma_rows_beside(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    q: Asked,
    t: Tabled,
    w: World,
    input: means_as::Plan,
    at: Scope,
    rows: Tuples,
)
    requires
        walks_terms(k, row0, after, row1, values_in(items), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        covers_extend(q, t, items),
        runs(q, w, after.s.named()),
        gives_so(q, t, w, input, at.part(0)),
        table(w, input, at.part(0)) == Ok::<Tuples, Stop>(rows),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row),
        forall|i: int|
            0 <= i < rows.len() ==> all_mean(
                made,
                at_row(q, t, bare_rows(rows), i),
                w,
                at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                items,
            ),
{
    let all = bare_rows(rows);
    assert forall|i: int| 0 <= i < rows.len() implies in_order((#[trigger] rows[i]).row) by {
        assert(all[i] == rows[i].row);
        assert(fits_row(q, t, all[i]));
    }
    assert forall|i: int| 0 <= i < rows.len() implies all_mean(
        made,
        at_row(q, t, all, i),
        w,
        at.part(9).on(i as nat, (#[trigger] rows[i]).row),
        items,
    ) by {
        let here = at.part(9).on(i as nat, rows[i].row);
        assert(all[i] == rows[i].row);
        lemma_asked_at(k, row0, q, t, all, i);
        let one = at_row(q, t, all, i);
        assert(asks(one, w, here));
        assert(covers_items(one, on_row(q, t, Seq::empty()), items));
        lemma_all_mean(k, row0, after, row1, items, made, one, on_row(q, t, Seq::empty()), w, here);
    }
}

/// A `map` that sets the terms of covered items over a plan of the table, whatever it drops:
/// without that it gives what the `extend` of the items allows.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_extend_beside(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    j: formal::Json,
    q: Asked,
    t: Tabled,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Extend,
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        covers_extend(q, t, items_of(s)),
        gives(j, k.s.named(), q, t),
        sets_so(set, items_of(s), made),
        p matches means_as::Plan::Map { input, set: sets, keep, drop } && keep is None && says_plan(
            j,
            *input,
        ) && sets.len() == set.len() && forall|i: int|
            0 <= i < set.len() ==> (#[trigger] sets[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                sets[i].1,
            ),
        runs(q, w, after.s.named()),
        super::frame::extends(k.s.named(), after.s.named()),
        stood(t, at),
    ensures
        gives_so(q, after_stage(q, t, s), w, without_drop(p), at),
        table(w, *p->Map_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row),
{
    super::staged::lemma_more_named(j, k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let items = items_of(s);
    let of = values_in(items);
    let p0 = without_drop(p);
    if let means_as::Plan::Map { input, set: sets, keep, drop } = p {
        assert(gives_so(q, t, w, *input, at.part(0)));
        assert(reads_so(sets, items, made)) by {
            assert forall|i: int| 0 <= i < sets.len() implies (#[trigger] sets[i]).0 == item_name(
                items[i],
            ) && says_term(made[i].0.formal(), sets[i].1) by {
                assert(set[i].0@ == item_name(items[i]) && set[i].1 == made[i].0);
            }
        }
        if let Ok(rows) = table(w, *input, at.part(0)) {
            lemma_rows_beside(k, row0, after, row1, items, made, q, t, w, *input, at, rows);
        }
        lemma_extend_here(q, t, s, made, w, p0, at);
    }
}

/// `extend`: a `map` that sets the terms that the walk makes of its items.
proof fn lemma_extend(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    j: formal::Json,
    r: formal::Json,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Extend,
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        covers_extend(q, t, items_of(s)),
        gives(j, k.s.named(), q, t),
        sets_so(set, items_of(s), made),
        is_node(r, "map"@, seq![("input"@, j), ("set"@, each_pair(set))]),
        super::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(r, after.s.named(), q, after_stage(q, t, s)),
{
    super::staged::lemma_more_named(j, k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let more = after_stage(q, t, s);
    let named = after.s.named();
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(more, at) implies #[trigger] gives_so(
        q,
        more,
        w,
        p,
        at,
    ) by {
        super::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
        lemma_map_read(r, j, set, p);
        if let means_as::Plan::Map { input, set: sets, keep, drop } = p {
            lemma_extend_beside(k, row0, after, row1, s, set, made, j, q, t, w, p, at);
            assert(drop.names =~= Seq::empty());
            assert(drop.like =~= Seq::empty());
            assert(without_drop(p) == p);
        }
    }
}

/// Whether the plan of `to` is a `map` that sets these terms over the plan of `from`, of which
/// any `map` with more on what it drops gives, without that, what the `extend` of the items
/// allows, over rows that are each in the order of their names.
pub(in crate::kql) open spec fn sets_beside(
    after: Kql,
    from: Table,
    to: Table,
    set: Seq<(String, Term)>,
    q: Asked,
    t: Tabled,
    of: Seq<Item>,
) -> bool {
    &&& is_node(
        to.plan.formal(),
        "map"@,
        seq![("input"@, from.plan.formal()), ("set"@, each_pair(set))],
    )
    &&& set.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> (#[trigger] set[i]).0@ == item_name(of[i])
    &&& forall|s: Stage, w: World, p: means_as::Plan, at: Scope|
        (s.is matches Does::Extend(items) && items@ == of) && sets_over(p, from, set) && runs(
            q,
            w,
            after.s.named(),
        ) && stood(t, at) ==> {
            &&& #[trigger] gives_so(q, after_stage(q, t, s), w, without_drop(p), at)
            &&& table(w, *p->Map_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row)
        }
}

/// Whether a plan is a `map` of these terms over the plan of `from`, which keeps all that it
/// does not drop.
pub(in crate::kql) open spec fn sets_over(
    p: means_as::Plan,
    from: Table,
    set: Seq<(String, Term)>,
) -> bool {
    p matches means_as::Plan::Map { input, set: sets, keep, drop } && keep is None && says_plan(
        from.plan.formal(),
        *input,
    ) && sets.len() == set.len() && forall|i: int|
        0 <= i < set.len() ==> (#[trigger] sets[i]).0 == set[i].0@ && says_term(
            set[i].1.formal(),
            sets[i].1,
        )
}

/// What the walk of covered items promises of the plan it makes, for a `map` that also drops.
/// It is said of any `extend` of the items.
pub(in crate::kql) open spec fn walks_beside(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Item>,
) -> bool {
    forall|q: Asked, w: World, t: Tabled, s: Stage|
        #![trigger beside_asked(before, from, q, w, t, s)]
        beside_asked(before, from, q, w, t, s) && (s.is matches Does::Extend(items) && items@ == of)
            && had_room(before, after) ==> exists|set: Seq<(String, Term)>| #[trigger]
            sets_beside(after, from, to, set, q, t, of)
}

/// Whether the walk of the items is asked of a table.
pub(in crate::kql) open spec fn beside_asked(
    before: Kql,
    from: Table,
    q: Asked,
    w: World,
    t: Tabled,
    s: Stage,
) -> bool {
    &&& at_work(before, from, q, t)
    &&& sees(q, w)
    &&& s.is matches Does::Extend(items) && covers_extend(q, t, items@)
    &&& stands(before, from, q, t)
}

/// What the lowering of `extend` makes lets a `map` drop besides.
pub(in crate::kql) proof fn lemma_beside(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Item>,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    columns: Seq<(String, Type)>,
    to: Table,
)
    requires
        walks_terms(k, row0, after, row1, values_in(of), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        sets_so(set, of, made),
        row1 == row0 && from.copies.keeps_none() ==> is_wider(from, to, set, columns),
    ensures
        walks_beside(k, from, after, to, of),
{
    assert forall|q: Asked, w: World, t: Tabled, s: Stage|
        #![trigger beside_asked(k, from, q, w, t, s)]
        beside_asked(k, from, q, w, t, s) && (s.is matches Does::Extend(items) && items@ == of)
            && had_room(k, after) implies exists|set: Seq<(String, Term)>| #[trigger]
        sets_beside(after, from, to, set, q, t, of) by {
        assert(items_of(s) == of);
        super::sourced::lemma_at_hand(k, q);
        assert(reads_table(k, row0, q, t));
        lemma_extend_goes_on(k, row0, after, row1, s, made, q, w, t);
        assert forall|s2: Stage, w2: World, p: means_as::Plan, at: Scope|
            (s2.is matches Does::Extend(items) && items@ == of) && sets_over(p, from, set) && runs(
                q,
                w2,
                after.s.named(),
            ) && stood(t, at) implies {
            &&& #[trigger] gives_so(q, after_stage(q, t, s2), w2, without_drop(p), at)
            &&& table(w2, *p->Map_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row)
        } by {
            assert(items_of(s2) == of);
            assert(covers_extend(q, t, items_of(s2)));
            lemma_extend_beside(
                k,
                row0,
                after,
                row1,
                s2,
                set,
                made,
                from.plan.formal(),
                q,
                t,
                w2,
                p,
                at,
            );
        }
        assert(sets_beside(after, from, to, set, q, t, of));
    }
}

// ------------------------------------------------------------------ the step of the walk
/// Whether columns are set to the terms made of some items.
pub(in crate::kql) open spec fn sets_so(
    set: Seq<(String, Term)>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
) -> bool {
    &&& set.len() == of.len()
    &&& made.len() == of.len()
    &&& forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0@ == item_name(of[i]) && set[i].1 == made[i].0
}

/// Whether some columns are those of some items, with the types that the walk gave them.
pub(in crate::kql) open spec fn typed_so(
    columns: Seq<(String, Type)>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
) -> bool {
    &&& columns.len() == of.len()
    &&& made.len() == of.len()
    &&& forall|i: int|
        0 <= i < columns.len() ==> (#[trigger] columns[i]).0@ == item_name(of[i]) && columns[i].1
            == made[i].1
}

/// Whether a table is another with columns set, and with those columns.
pub(in crate::kql) open spec fn is_wider(
    from: Table,
    to: Table,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
) -> bool {
    &&& is_node(
        to.plan.formal(),
        "map"@,
        seq![("input"@, from.plan.formal()), ("set"@, each_pair(set))],
    )
    &&& known(to.columns@) == set_columns(known(from.columns@), known(columns), columns.len())
    &&& to.open == from.open
    &&& to.order == from.order
    &&& to.copies.keeps_none()
    &&& typed_split(from.split@) ==> typed_split(to.split@)
}

/// The walk of covered items goes on, whatever rows there are, and gives each its type.
proof fn lemma_extend_goes_on(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    made: Seq<(Term, Type)>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        reads_table(k, row0, q, t),
        covers_extend(q, t, items_of(s)),
        sees(q, w),
        all_apart(k.s.named()),
    ensures
        goes_with(unbound(q), k, after),
        row1 == row0,
        had_room(k, after) ==> forall|n: int|
            0 <= n < made.len() ==> (#[trigger] made[n]).1 == type_of(
                on_row(q, t, Seq::empty()),
                item_value(items_of(s)[n]),
            ),
{
    let items = items_of(s);
    let shape = on_row(q, t, Seq::empty());
    let rows = choose|rows: Seq<Record>|
        rows.len() > 0 && all_fit(q, t, rows) && #[trigger] covers_items(
            at_row(q, t, rows, 0),
            shape,
            items,
        );
    let one = at_row(q, t, rows, 0);
    lemma_asked_at(k, row0, q, t, rows, 0);
    let here = Scope {
        row: one.row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: Site { run: arbitrary(), way: Seq::empty() },
    };
    assert(asks(one, w, here));
    lemma_all_mean(k, row0, after, row1, items, made, one, shape, w, here);
    let v = super::frame::lemma_run_with(q, w, after.s.named());
    assert(asks(one, v, here));
    lemma_all_mean(k, row0, after, row1, items, made, one, shape, v, here);
    if had_room(k, after) {
        assert forall|n: int| 0 <= n < made.len() implies (#[trigger] made[n]).1 == type_of(
            shape,
            item_value(items[n]),
        ) by {
            assert(means_term(made[n], one, v, here, item_value(items[n])));
        }
    }
}

/// What the lowering of `extend` makes is a `map` of the table it had.
pub(in crate::kql) proof fn lemma_extended(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Item>,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    to: Table,
)
    requires
        all_new(of),
        walks_terms(k, row0, after, row1, values_in(of), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        sets_so(set, of, made),
        typed_so(columns, of, made),
        row1 == row0 && from.copies.keeps_none() ==> is_wider(from, to, set, columns),
    ensures
        walks_extend(k, from, after, to, of),
{
    assert forall|s: Stage|
        (s.is matches Does::Extend(items) && items@ == of) implies #[trigger] walks_stage(
        k,
        from,
        after,
        to,
        s,
    ) by {
        assert(items_of(s) == of);
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
                q,
                t,
                s,
            ) implies carries(k, from, after, to, q, t, after_stage(q, t, s)) by {
            if super::rewritten::covers_rewrite(q, t, of) {
                super::rewritten::lemma_covers_new(q, t, of);
            }
            super::sourced::lemma_at_hand(k, q);
            assert(reads_table(k, row0, q, t));
            lemma_extend_goes_on(k, row0, after, row1, s, made, q, w, t);
            let u = after_stage(q, t, s);
            lemma_new_is_given(of);
            lemma_taken(q, t, s);
            if had_room(k, after) {
                lemma_named_so(q, t, s, t.columns, of.len());
                let more = columns_typed(made_names(t.columns, s), item_types(q, t, s, of.len()));
                assert(known(columns) =~= more) by {
                    assert forall|i: int| 0 <= i < of.len() implies known(columns)[i]
                        == #[trigger] more[i] by {
                        assert(columns[i].0@ == item_name(of[i]) && columns[i].1 == made[i].1);
                    }
                }
                super::staged::lemma_at_work_on(k, after, from, q, t);
                assert(at_work(after, to, q, u));
                if stands(k, from, q, t) {
                    lemma_extend(
                        k,
                        row0,
                        after,
                        row1,
                        s,
                        set,
                        made,
                        from.plan.formal(),
                        to.plan.formal(),
                        q,
                        t,
                    );
                }
            }
        }
    }
}

// ------------------------------------------------------------------ that it covers something
/// An `extend` that gives a new column a whole number is covered, over any table that has no
/// `string` column of which the query asks: what is asked of the items is not more than can be.
proof fn check_a_number_is_covered(q: Asked, t: Tabled, it: Item, e: Expr)
    requires
        it.gives matches Gives::Named(name, Some(value)) && value == e && doubled(name@) == name@,
        e.says matches Says::Literal(literal) && literal.value matches Some((c, ty)) && ty
            == Type::Long && crate::told::value_in(c) is Some,
        forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str) || !q.names.contains(c),
    ensures
        covers_extend(q, t, seq![it]),
{
    let of = seq![it];
    let shape = on_row(q, t, Seq::empty());
    assert forall|rows: Seq<Record>, i: int| 0 <= i < rows.len() implies #[trigger] covers_items(
        at_row(q, t, rows, i),
        shape,
        of,
    ) by {
        let here = at_row(q, t, rows, i);
        assert(item_value(it) == e);
        assert(covered(here, e));
        assert(type_of(here, e) == Type::Long && type_of(shape, e) == Type::Long);
    }
    let rows: Seq<Record> = seq![Seq::empty()];
    assert(all_fit(q, t, rows)) by {
        assert forall|i: int| 0 <= i < rows.len() implies fits_row(q, t, #[trigger] rows[i]) by {
            assert(rows[i] =~= Seq::empty());
        }
    }
    assert(covers_items(at_row(q, t, rows, 0), shape, of));
}

} // verus!
