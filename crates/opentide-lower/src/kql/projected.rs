//! `project` (#5243): the lowering of a stage that leaves only the columns it lists makes the
//! rows that KQL's meaning allows, and the columns that KQL says the table has after it.
//!
//! What is covered is an item that is a column of the rows by its name alone, which stays as
//! it is, and one that names its column and gives it a value, as [`super::extended`] has it.
//! A column that stays and has no value is not in the row that a module makes. The meaning
//! says that this is the same row ([`same_but_nulls`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use super::staged::typed_split;
use opentide_semantics::env::{Fate, Scope, Site, Stop, as_map, both, each, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::staying;
use opentide_semantics::value::{Record, Text, Value, below, column, in_order, one, over, with};
use vstd::prelude::*;

use super::Kql;
use super::extended::{
    all_mean, all_own, bared, covers_items, is_new, is_own, is_plain, item_name, item_value,
    lemma_all_mean, lemma_bare_each, lemma_named_so, lemma_one_fate, lemma_own_is_told,
    names_plain, typed_so, values_in,
};
use super::frame::{covered, goes_on, had_room, known, means_term, walks_terms};
use super::meaning::tables::named::{
    apart, first_names, gives_many, is_made, item_row, items_at, items_of, made_at, made_names,
    made_rows, put_items, refuses_items, same_but_nulls, untyped,
};
use super::meaning::tables::rows::{has_column, picks, row_by_row, then};
use super::meaning::tables::shapes::{columns_typed, item_types};
use super::meaning::tables::{at_row, on_row};
use super::meaning::values::{asks, reading};
use super::meaning::{self, Asked, Tabled, found, loose, type_of};
use super::scalar::Row;
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so,
    lemma_asked_at, reads_table, runs, sees, stands, stood, walks_stage,
};
use super::tree::{Does, Expr, Gives, Item, Says, Stage, Stands};
use super::types::{Table, Type};
use crate::cql::flow::maps::{lemma_projects, says_map};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each as each_name, each_pair, says_plan, says_term};
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_over_in_order, lemma_over_map,
    lemma_staying_less, lemma_with_in_order, lemma_with_map, less, not_listed,
};
use crate::told::outcomes;
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what is covered
/// Whether a column that stays is one of the table's, without a `.` in its name: where a row
/// does not have such a one, the name reads a part of another column.
pub(in crate::kql) open spec fn stays_well(t: Tabled, it: Item) -> bool {
    is_plain(it) ==> found(t.columns, item_name(it)) is Some && !item_name(it).contains('.')
}

/// Whether the proof covers a `project` over the rows of a table: over each that may come,
/// and over some row at all, for a table may be empty and the walk is the same.
pub(in crate::kql) open spec fn covers_project(q: Asked, t: Tabled, of: Seq<Item>) -> bool {
    let shape = on_row(q, t, Seq::empty());
    &&& all_own(of)
    &&& names_plain(of)
    &&& forall|i: int| 0 <= i < of.len() ==> stays_well(t, #[trigger] of[i])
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

/// What the walk of a `project` with these items promises, as any stage that has them.
pub(in crate::kql) open spec fn walks_project(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Item>,
) -> bool {
    forall|s: Stage|
        (s.is matches Does::Project(items) && items@ == of) ==> #[trigger] walks_stage(
            before,
            from,
            after,
            to,
            s,
        )
}

// ------------------------------------------------------------------ what is set and what stays
/// How many of the first `n` items are set.
pub(in crate::kql) open spec fn set_before(kept: Seq<bool>, n: nat) -> nat
    decreases n,
{
    if 0 < n <= kept.len() {
        set_before(kept, (n - 1) as nat) + if kept[n - 1] {
            0nat
        } else {
            1nat
        }
    } else {
        0
    }
}

pub(in crate::kql) proof fn lemma_set_before(kept: Seq<bool>, m: nat, n: nat)
    requires
        m <= n <= kept.len(),
    ensures
        set_before(kept, m) <= set_before(kept, n) <= n,
        m < n && !kept[m as int] ==> set_before(kept, m) < set_before(kept, n),
    decreases n,
{
    if m < n {
        lemma_set_before(kept, m, (n - 1) as nat);
    } else if n > 0 {
        lemma_set_before(kept, (m - 1) as nat, (n - 1) as nat);
    }
}

pub(in crate::kql) proof fn lemma_set_before_more(kept: Seq<bool>, more: bool, n: nat)
    requires
        n <= kept.len(),
    ensures
        set_before(kept.push(more), n) == set_before(kept, n),
    decreases n,
{
    if n > 0 {
        lemma_set_before_more(kept, more, (n - 1) as nat);
    }
}

/// Whether some item that stays, or one that is set, has this name.
#[verifier::opaque]
pub(in crate::kql) open spec fn from_item(
    of: Seq<Item>,
    kept: Seq<bool>,
    stays: bool,
    name: Text,
) -> bool {
    exists|i: int| 0 <= i < kept.len() && #[trigger] kept[i] == stays && item_name(of[i]) == name
}

/// Which item it is.
proof fn lemma_which_item(of: Seq<Item>, kept: Seq<bool>, stays: bool, name: Text) -> (i: int)
    requires
        from_item(of, kept, stays, name),
    ensures
        0 <= i < kept.len(),
        kept[i] == stays,
        item_name(of[i]) == name,
{
    reveal(from_item);
    choose|i: int| 0 <= i < kept.len() && #[trigger] kept[i] == stays && item_name(of[i]) == name
}

proof fn lemma_is_item(of: Seq<Item>, kept: Seq<bool>, i: int)
    requires
        0 <= i < kept.len(),
    ensures
        from_item(of, kept, kept[i], item_name(of[i])),
{
    reveal(from_item);
}

/// Whether the columns that are set and those that stay are those of some items, each in
/// their order.
#[verifier::opaque]
pub(in crate::kql) open spec fn split_so(
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
) -> bool {
    &&& made.len() == of.len()
    &&& kept.len() == of.len()
    &&& set.len() == set_before(kept, kept.len())
    &&& forall|i: int|
        0 <= i < kept.len() ==> if #[trigger] kept[i] {
            is_plain(of[i]) && has_text(stay, item_name(of[i]))
        } else {
            set[set_before(kept, i as nat) as int].0@ == item_name(of[i]) && set[set_before(
                kept,
                i as nat,
            ) as int].1 == made[i].0
        }
    &&& forall|j: int| 0 <= j < stay.len() ==> from_item(of, kept, true, (#[trigger] stay[j])@)
}

/// Of no items nothing is set and nothing stays.
pub(in crate::kql) proof fn lemma_split_none(of: Seq<Item>)
    requires
        of.len() == 0,
    ensures
        split_so(Seq::empty(), Seq::empty(), of, Seq::empty(), Seq::empty()),
{
    reveal(split_so);
}

/// Whether one of some texts is this.
#[verifier::opaque]
pub(in crate::kql) open spec fn has_text(of: Seq<String>, name: Text) -> bool {
    exists|j: int| 0 <= j < of.len() && (#[trigger] of[j])@ == name
}

/// One item more: each item is still set in its place, or stays.
#[verifier::spinoff_prover]
proof fn lemma_split_item(
    set0: Seq<(String, Term)>,
    stay0: Seq<String>,
    of: Seq<Item>,
    n: int,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    more: (Term, Type),
    plain: bool,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    i: int,
)
    requires
        0 <= n < of.len(),
        split_so(set0, stay0, of.take(n), made, kept),
        plain ==> is_plain(of[n]) && set == set0 && stay.len() == stay0.len() + 1
            && stay.drop_last() == stay0 && stay.last()@ == item_name(of[n]),
        !plain ==> stay == stay0 && set.len() == set0.len() + 1 && set.drop_last() == set0
            && set.last().0@ == item_name(of[n]) && set.last().1 == more.0,
        0 <= i <= n,
    ensures
        ({
            let (all, now) = (of.take(n + 1), kept.push(plain));
            if now[i] {
                is_plain(all[i]) && has_text(stay, item_name(all[i]))
            } else {
                let k = set_before(now, i as nat) as int;
                set[k].0@ == item_name(all[i]) && set[k].1 == made.push(more)[i].0
            }
        }),
{
    reveal(split_so);
    let (few, all) = (of.take(n), of.take(n + 1));
    let now = kept.push(plain);
    assert(all[i] == of[i]);
    lemma_set_before_more(kept, plain, i as nat);
    if i < n {
        assert(all[i] == few[i] && now[i] == kept[i]);
        if kept[i] {
            lemma_more_text(stay0, stay, item_name(all[i]));
        } else {
            lemma_set_before(kept, i as nat, kept.len());
            let k = set_before(kept, i as nat) as int;
            assert(set.len() > set0.len() ==> set.drop_last()[k] == set[k]);
        }
    } else if plain {
        reveal(has_text);
        assert(stay[stay.len() - 1]@ == item_name(all[i]));
    }
}

/// One item more: each name that stays is still an item's.
#[verifier::spinoff_prover]
proof fn lemma_split_name(
    set0: Seq<(String, Term)>,
    stay0: Seq<String>,
    of: Seq<Item>,
    n: int,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    more: (Term, Type),
    plain: bool,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    j: int,
)
    requires
        0 <= n < of.len(),
        split_so(set0, stay0, of.take(n), made, kept),
        plain ==> is_plain(of[n]) && set == set0 && stay.len() == stay0.len() + 1
            && stay.drop_last() == stay0 && stay.last()@ == item_name(of[n]),
        !plain ==> stay == stay0 && set.len() == set0.len() + 1 && set.drop_last() == set0
            && set.last().0@ == item_name(of[n]) && set.last().1 == more.0,
        0 <= j < stay.len(),
    ensures
        from_item(of.take(n + 1), kept.push(plain), true, stay[j]@),
{
    reveal(split_so);
    let (few, all) = (of.take(n), of.take(n + 1));
    let now = kept.push(plain);
    assert(all[n] == of[n]);
    if j < stay0.len() {
        assert(stay.len() > stay0.len() ==> stay.drop_last()[j] == stay[j]);
        assert(stay[j] == stay0[j]);
        let i = lemma_which_item(few, kept, true, stay0[j]@);
        assert(all[i] == few[i] && now[i] == kept[i]);
        lemma_is_item(all, now, i);
    } else {
        assert(now[n]);
        lemma_is_item(all, now, n);
    }
}

/// One item more, which stays or is set.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_split_more(
    set0: Seq<(String, Term)>,
    stay0: Seq<String>,
    of: Seq<Item>,
    n: int,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    more: (Term, Type),
    plain: bool,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
)
    requires
        0 <= n < of.len(),
        split_so(set0, stay0, of.take(n), made, kept),
        plain ==> is_plain(of[n]) && set == set0 && stay.len() == stay0.len() + 1
            && stay.drop_last() == stay0 && stay.last()@ == item_name(of[n]),
        !plain ==> stay == stay0 && set.len() == set0.len() + 1 && set.drop_last() == set0
            && set.last().0@ == item_name(of[n]) && set.last().1 == more.0,
    ensures
        split_so(set, stay, of.take(n + 1), made.push(more), kept.push(plain)),
{
    reveal(split_so);
    let all = of.take(n + 1);
    let now = kept.push(plain);
    let made1 = made.push(more);
    lemma_set_before_more(kept, plain, kept.len());
    assert forall|i: int| 0 <= i < now.len() implies if #[trigger] now[i] {
        is_plain(all[i]) && has_text(stay, item_name(all[i]))
    } else {
        set[set_before(now, i as nat) as int].0@ == item_name(all[i]) && set[set_before(
            now,
            i as nat,
        ) as int].1 == made1[i].0
    } by {
        lemma_split_item(set0, stay0, of, n, made, kept, more, plain, set, stay, i);
    }
    assert forall|j: int| 0 <= j < stay.len() implies from_item(
        all,
        now,
        true,
        (#[trigger] stay[j])@,
    ) by {
        lemma_split_name(set0, stay0, of, n, made, kept, more, plain, set, stay, j);
    }
}

/// A text of some is one of those and one more.
proof fn lemma_more_text(few: Seq<String>, all: Seq<String>, name: Text)
    requires
        has_text(few, name),
        all == few || all.len() == few.len() + 1 && all.drop_last() == few,
    ensures
        has_text(all, name),
{
    reveal(has_text);
    let j = choose|j: int| 0 <= j < few.len() && (#[trigger] few[j])@ == name;
    assert(all.len() > few.len() ==> all.drop_last()[j] == all[j]);
    assert(all[j] == few[j]);
}

// ------------------------------------------------------------------ the columns
/// Names that are all apart need no number.
pub(in crate::kql) proof fn lemma_apart(names: Seq<Text>, n: nat)
    requires
        n <= names.len(),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        apart(names, n) == names.take(n as int),
    decreases n,
{
    if n > 0 {
        let done = names.take(n - 1);
        lemma_apart(names, (n - 1) as nat);
        assert(!has_column(untyped(done), names[n - 1])) by {
            if has_column(untyped(done), names[n - 1]) {
                let i = choose|i: int|
                    0 <= i < untyped(done).len() && (#[trigger] untyped(done)[i]).0 == names[n - 1];
                assert(names[i] == names[n - 1]);
            }
        }
        assert(done.push(names[n - 1]) =~= names.take(n as int));
    } else {
        assert(names.take(0) =~= Seq::empty());
    }
}

/// The names and types of the columns that `project` makes.
proof fn lemma_project_names(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Project,
        all_own(items_of(s)),
    ensures
        ({
            let (items, names) = (items_of(s), made_names(t.columns, s));
            let types = item_types(q, t, s, items.len());
            &&& names.len() == items.len() && types.len() == items.len()
            &&& forall|k: int| 0 <= k < items.len() ==> #[trigger] names[k] == item_name(items[k])
            &&& forall|k: int|
                0 <= k < items.len() ==> #[trigger] types[k] == type_of(
                    on_row(q, t, Seq::empty()),
                    item_value(items[k]),
                )
        }),
{
    let items = items_of(s);
    let first = first_names(t.columns, Seq::empty(), items, items.len());
    lemma_own_is_told(items);
    lemma_named_so(q, t, s, Seq::empty(), items.len());
    assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i]
        != #[trigger] first[j] by {
        assert(item_name(items[i]) != item_name(items[j]));
    }
    lemma_apart(first, first.len());
    assert(first.take(first.len() as int) =~= first);
}

/// Kusto takes such items, and each gives one column.
proof fn lemma_taken(t: Tabled, s: Stage)
    requires
        s.is is Project,
        all_own(items_of(s)),
    ensures
        !refuses_items(t.columns, s),
        !gives_many(s),
{
    let items = items_of(s);
    assert forall|k: int| 0 <= k < items.len() implies !super::meaning::tables::named::lacks_value(
        #[trigger] items[k],
    ) && !(items[k].gives is Several) by {
        assert(is_own(items[k]));
    }
    assert forall|j: int, k: int|
        0 <= j < k < items.len() && super::meaning::tables::named::says_name(
            #[trigger] items[j],
        ) is Some implies super::meaning::tables::named::says_name(items[j])
        != super::meaning::tables::named::says_name(#[trigger] items[k]) by {
        assert(is_own(items[j]) && is_own(items[k]));
        assert(item_name(items[j]) != item_name(items[k]));
    }
}

/// What the table is after a `project` that Kusto takes.
pub(in crate::kql) proof fn lemma_made_columns(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Project,
        all_own(items_of(s)),
    ensures
        after_stage(q, t, s).columns == columns_typed(
            made_names(t.columns, s),
            item_types(q, t, s, items_of(s).len()),
        ),
        !after_stage(q, t, s).open,
        after_stage(q, t, s).stored == t.stored,
        after_stage(q, t, s).given == t.given,
        after_stage(q, t, s).may == then(t.may, made_rows(q, t, s)),
{
    lemma_taken(t, s);
}

/// A column of some with their types is one of them.
pub(in crate::kql) proof fn lemma_found_typed(columns: Seq<(Text, Type)>, c: Text, ty: Type)
    requires
        found(columns, c) == Some(ty),
    ensures
        exists|i: int| 0 <= i < columns.len() && #[trigger] columns[i] == (c, ty),
    decreases columns.len(),
{
    if columns.len() > 0 && columns[0].0 != c {
        let rest = columns.drop_first();
        lemma_found_typed(rest, c, ty);
        let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == (c, ty);
        assert(columns[i + 1] == (c, ty));
    } else if columns.len() > 0 {
        assert(columns[0] == (c, ty));
    }
}

// ------------------------------------------------------------------ the rows
/// What a column that stays holds, as its type has it.
spec fn left_of(row: Record, name: Text, ty: Type) -> Value {
    let held = column(Value::Map(row), name);
    if one(held) is Missing {
        Value::Missing
    } else if loose(ty) {
        held
    } else {
        one(held)
    }
}

/// A name without a `.` reads nothing of a row without that column.
proof fn lemma_below(of: Value, name: Text, most: nat)
    requires
        !name.contains('.'),
    ensures
        below(of, name, most) is Missing,
    decreases most,
{
    if of is Map && most > 1 && most <= name.len() {
        assert(name[most - 1] != '.') by {
            assert(name.contains(name[most - 1]));
        }
        lemma_below(of, name, (most - 1) as nat);
    }
}

/// What a row has under such a name.
pub(in crate::kql) proof fn lemma_held(row: Record, name: Text)
    requires
        in_order(row),
        !name.contains('.'),
    ensures
        column(Value::Map(row), name) == if as_map(row).contains_key(name) {
            as_map(row)[name]
        } else {
            Value::Missing
        },
{
    if as_map(row).contains_key(name) {
        lemma_column_there(row, name);
    } else {
        reveal(column);
        crate::told::applied::lemma_keys(row, name);
        lemma_below(Value::Map(row), name, name.len());
    }
}

/// What a column that stays holds is what its item may come to.
proof fn lemma_left_is_meant(q: Asked, t: Tabled, rows: Seq<Record>, i: int, it: Item)
    requires
        0 <= i < rows.len(),
        fits_row(q, t, rows[i]),
        t.stored == Map::<Text, Text>::empty(),
        is_plain(it),
        stays_well(t, it),
        covered(at_row(q, t, rows, i), item_value(it)),
    ensures
        found(t.columns, item_name(it)) == Some(type_of(at_row(q, t, rows, i), item_value(it))),
        meaning::value(at_row(q, t, rows, i), item_value(it))(
            Ok(left_of(rows[i], item_name(it), type_of(at_row(q, t, rows, i), item_value(it)))),
        ),
{
    let here = at_row(q, t, rows, i);
    let (e, name) = (item_value(it), item_name(it));
    let ty = found(t.columns, name)->0;
    let held = column(Value::Map(rows[i]), name);
    assert(doubled(name) == name);
    assert(type_of(here, e) == ty);
    lemma_held(rows[i], name);
    assert(meaning::value(here, e) == meaning::plain(here, e));
    assert(meaning::plain(here, e) == meaning::read(here, name, ty));
    if ty == Type::Str {
        assert(found(t.columns, name) == Some(Type::Str) && q.names.contains(name));
    }
    let v = left_of(rows[i], name, ty);
    if loose(ty) {
        assert(reading(held, false, held));
        assert(outcomes::just(held)(Ok::<Value, Stop>(held)));
    }
}

/// What some places give, and the same with values that are there between them: both stop
/// alike, and where they do not the values are the same.
pub(in crate::kql) proof fn lemma_between(
    vs: Seq<Fate<Value>>,
    all: Seq<Fate<Value>>,
    kept: Seq<bool>,
    n: nat,
)
    requires
        n <= kept.len() == all.len(),
        vs.len() == set_before(kept, kept.len()),
        forall|i: int|
            0 <= i < kept.len() ==> if #[trigger] kept[i] {
                all[i] is Ok
            } else {
                all[i] == vs[set_before(kept, i as nat) as int]
            },
    ensures
        match (each(set_before(kept, n), |i: int| vs[i]), each(n, |i: int| all[i])) {
            (Ok(few), Ok(many)) => {
                &&& few.len() == set_before(kept, n) && many.len() == n
                &&& forall|i: int|
                    0 <= i < n ==> if #[trigger] kept[i] {
                        many[i] == all[i]->Ok_0
                    } else {
                        many[i] == few[set_before(kept, i as nat) as int]
                    }
            },
            (Err(a), Err(b)) => a == b,
            _ => false,
        },
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_between(vs, all, kept, m);
        let (f, g) = (|i: int| vs[i], |i: int| all[i]);
        assert(kept[m as int] || !kept[m as int]);
        assert(g(m as int) == all[m as int]);
        if !kept[m as int] {
            assert(set_before(kept, n) == set_before(kept, m) + 1);
            assert(f(set_before(kept, m) as int) == all[m as int]);
        }
        if let (Ok(few), Ok(many)) = (each(set_before(kept, n), f), each(n, g)) {
            assert forall|i: int| 0 <= i < n implies if #[trigger] kept[i] {
                many[i] == all[i]->Ok_0
            } else {
                many[i] == few[set_before(kept, i as nat) as int]
            } by {
                if i < m && !kept[i] {
                    lemma_set_before(kept, i as nat, m);
                }
            }
        }
    }
}

/// A record filled from nothing with columns of names that are all apart has each.
pub(in crate::kql) proof fn lemma_filled(of: Record, names: Seq<Text>)
    requires
        of.len() == names.len(),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 == names[i],
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        forall|c: Text| #[trigger]
            as_map(of).contains_key(c) ==> exists|i: int|
                0 <= i < of.len() && #[trigger] names[i] == c && as_map(of)[c] == of[i].1,
        forall|i: int|
            0 <= i < of.len() ==> as_map(of).contains_key(#[trigger] names[i]) && as_map(
                of,
            )[names[i]] == of[i].1,
    decreases of.len(),
{
    if of.len() > 0 {
        let (rest, few) = (of.drop_last(), names.drop_last());
        lemma_filled(rest, few);
        let n = of.len() - 1;
        assert(of.last() == of[n]);
        assert(as_map(of) == as_map(rest).insert(names[n], of[n].1));
        assert forall|c: Text| #[trigger] as_map(of).contains_key(c) implies exists|i: int|
            0 <= i < of.len() && #[trigger] names[i] == c && as_map(of)[c] == of[i].1 by {
            if c == names[n] {
                assert(names[n] == c);
            } else {
                assert(as_map(rest).contains_key(c));
                let i = choose|i: int|
                    0 <= i < rest.len() && #[trigger] few[i] == c && as_map(rest)[c] == rest[i].1;
                assert(names[i] == c && of[i] == rest[i]);
            }
        }
        assert forall|i: int| 0 <= i < of.len() implies as_map(of).contains_key(#[trigger] names[i])
            && as_map(of)[names[i]] == of[i].1 by {
            if i < n {
                assert(few[i] == names[i] && rest[i] == of[i]);
                assert(names[i] != names[n]);
            }
        }
    }
}

/// The row that a `project` makes has each of its columns with what its item came to.
proof fn lemma_row_put(names: Seq<Text>, vs: Seq<Fate<Value>>, n: nat)
    requires
        n <= names.len() == vs.len(),
        forall|i: int| 0 <= i < names.len() ==> doubled(#[trigger] names[i]) == names[i],
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        ({
            let made = put_items(Map::empty(), Seq::empty(), names, vs, n);
            &&& in_order(made)
            &&& forall|c: Text| #[trigger]
                as_map(made).contains_key(c) ==> exists|i: int|
                    0 <= i < n && #[trigger] names[i] == c && as_map(made)[c] == vs[i]->Ok_0
            &&& forall|i: int|
                0 <= i < n ==> as_map(made).contains_key(#[trigger] names[i]) && as_map(
                    made,
                )[names[i]] == vs[i]->Ok_0
        }),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_row_put(names, vs, m);
        let before = put_items(Map::empty(), Seq::empty(), names, vs, m);
        assert(doubled(names[m as int]) == names[m as int]);
        lemma_with_map(before, names[m as int], vs[m as int]->Ok_0);
        lemma_with_in_order(before, names[m as int], vs[m as int]->Ok_0);
        let made = put_items(Map::empty(), Seq::empty(), names, vs, n);
        assert(made == with(before, names[m as int], vs[m as int]->Ok_0));
        assert forall|i: int| 0 <= i < n implies as_map(made).contains_key(#[trigger] names[i])
            && as_map(made)[names[i]] == vs[i]->Ok_0 by {
            if i < m {
                assert(names[i] != names[m as int]);
            }
        }
        assert forall|c: Text| #[trigger] as_map(made).contains_key(c) implies exists|i: int|
            0 <= i < n && #[trigger] names[i] == c && as_map(made)[c] == vs[i]->Ok_0 by {
            if c == names[m as int] {
                assert(names[m as int] == c);
            } else {
                assert(as_map(before).contains_key(c));
                let i = choose|i: int|
                    0 <= i < m && #[trigger] names[i] == c && as_map(before)[c] == vs[i]->Ok_0;
                assert(names[i] == c);
            }
        }
    }
}

/// What the items of a stage are at a row, in the module: which stay, and what sets the
/// others.
#[verifier::opaque]
pub(in crate::kql) open spec fn reads_split(
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
) -> bool {
    &&& made.len() == of.len()
    &&& kept.len() == of.len()
    &&& sets.len() == set_before(kept, kept.len())
    &&& forall|i: int|
        0 <= i < kept.len() ==> if #[trigger] kept[i] {
            is_plain(of[i]) && stay.contains(item_name(of[i]))
        } else {
            sets[set_before(kept, i as nat) as int].0 == item_name(of[i]) && says_term(
                made[i].0.formal(),
                sets[set_before(kept, i as nat) as int].1,
            )
        }
    &&& forall|name: Text| #[trigger] stay.contains(name) ==> from_item(of, kept, true, name)
}

/// What one item is there.
proof fn lemma_split_at(
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    i: int,
)
    requires
        reads_split(sets, stay, of, made, kept),
        0 <= i < of.len(),
    ensures
        kept[i] ==> is_plain(of[i]) && stay.contains(item_name(of[i])),
        !kept[i] ==> set_before(kept, i as nat) < sets.len() && sets[set_before(
            kept,
            i as nat,
        ) as int].0 == item_name(of[i]) && says_term(
            made[i].0.formal(),
            sets[set_before(kept, i as nat) as int].1,
        ),
{
    reveal(reads_split);
    lemma_set_before(kept, i as nat, kept.len());
}

/// How many there are.
proof fn lemma_split_sizes(
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
)
    requires
        reads_split(sets, stay, of, made, kept),
    ensures
        made.len() == of.len(),
        kept.len() == of.len(),
        sets.len() == set_before(kept, kept.len()),
{
    reveal(reads_split);
}

/// The number of the item that the `k`-th column set is of.
pub(in crate::kql) open spec fn nth_set(kept: Seq<bool>, k: nat, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else if set_before(kept, (n - 1) as nat) == k && !kept[n - 1] {
        n - 1
    } else {
        nth_set(kept, k, (n - 1) as nat)
    }
}

pub(in crate::kql) proof fn lemma_nth_set(kept: Seq<bool>, k: nat, n: nat)
    requires
        n <= kept.len(),
        k < set_before(kept, n),
    ensures
        0 <= nth_set(kept, k, n) < n,
        !kept[nth_set(kept, k, n)],
        set_before(kept, nth_set(kept, k, n) as nat) == k,
    decreases n,
{
    if n > 0 && !(set_before(kept, (n - 1) as nat) == k && !kept[n - 1]) {
        lemma_nth_set(kept, k, (n - 1) as nat);
    }
}

/// What each item came to at a row: a column that stays what it holds, the others what sets
/// them.
spec fn fates_of(
    row: Record,
    of: Seq<Item>,
    types: Seq<Type>,
    kept: Seq<bool>,
    vs: Seq<Fate<Value>>,
) -> Seq<Fate<Value>> {
    Seq::new(
        of.len(),
        |i: int|
            if kept[i] {
                Ok(left_of(row, item_name(of[i]), types[i]))
            } else {
                vs[set_before(kept, i as nat) as int]
            },
    )
}

/// The item that a `map` sets a column for.
proof fn lemma_set_for(
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    k: int,
) -> (i: int)
    requires
        reads_split(sets, stay, of, made, kept),
        0 <= k < sets.len(),
    ensures
        0 <= i < of.len(),
        !kept[i],
        set_before(kept, i as nat) == k,
        sets[k].0 == item_name(of[i]),
{
    lemma_split_sizes(sets, stay, of, made, kept);
    lemma_nth_set(kept, k as nat, kept.len());
    let i = nth_set(kept, k as nat, kept.len());
    lemma_split_at(sets, stay, of, made, kept, i);
    i
}

/// Two items of one name are one.
proof fn lemma_one_item(of: Seq<Item>, i: int, j: int)
    requires
        all_own(of),
        0 <= i < of.len(),
        0 <= j < of.len(),
        item_name(of[i]) == item_name(of[j]),
    ensures
        i == j,
{
    if i < j {
        assert(item_name(of[i]) != item_name(of[j]));
    } else if j < i {
        assert(item_name(of[j]) != item_name(of[i]));
    }
}

/// No two of them are one.
proof fn lemma_sets_apart(
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
)
    requires
        all_own(of),
        reads_split(sets, stay, of, made, kept),
    ensures
        forall|a: int, b: int|
            0 <= a < b < sets.len() ==> #[trigger] sets[a].0 != #[trigger] sets[b].0,
{
    assert forall|a: int, b: int| 0 <= a < b < sets.len() implies #[trigger] sets[a].0
        != #[trigger] sets[b].0 by {
        let i = lemma_set_for(sets, stay, of, made, kept, a);
        let j = lemma_set_for(sets, stay, of, made, kept, b);
        if sets[a].0 == sets[b].0 {
            lemma_one_item(of, i, j);
        }
    }
}

/// The columns of a row once some are set and only those that stay are left of its own.
proof fn lemma_set_row(
    row: Record,
    sets: Seq<(Text, means_as::Term)>,
    keep: means_as::Naming,
    drop: means_as::Naming,
    values: Seq<Value>,
)
    requires
        in_order(row),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        values.len() == sets.len(),
        forall|a: int, b: int|
            0 <= a < b < sets.len() ==> #[trigger] sets[a].0 != #[trigger] sets[b].0,
    ensures
        ({
            let made = set_on(row, sets, Some(keep), drop, values);
            &&& in_order(made)
            &&& forall|k: int|
                0 <= k < sets.len() ==> as_map(made).contains_key((#[trigger] sets[k]).0) && as_map(
                    made,
                )[sets[k].0] == values[k]
            &&& forall|c: Text|
                (forall|k: int| 0 <= k < sets.len() ==> (#[trigger] sets[k]).0 != c) ==> (
                #[trigger] as_map(made).contains_key(c) == (as_map(row).contains_key(c)
                    && keep.names.contains(c))) && (as_map(made).contains_key(c) ==> as_map(made)[c]
                    == as_map(row)[c])
        }),
{
    let left = staying(row, Some(keep), drop);
    let set = Seq::new(sets.len(), |k: int| (sets[k].0, values[k]));
    let names = Seq::new(sets.len(), |k: int| sets[k].0);
    let made = over(left, set);
    lemma_staying_less(row, keep, drop);
    lemma_less_map(row, not_listed(keep));
    lemma_filter_in_order(row, |c: (Text, Value)| !(not_listed(keep))(c.0));
    assert(left == less(row, not_listed(keep)));
    lemma_over_in_order(left, set);
    lemma_over_map(left, set);
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(sets[i].0 != sets[j].0);
    }
    lemma_filled(set, names);
    assert forall|k: int| 0 <= k < sets.len() implies as_map(made).contains_key(
        (#[trigger] sets[k]).0,
    ) && as_map(made)[sets[k].0] == values[k] by {
        assert(names[k] == sets[k].0);
        assert(set[k].1 == values[k]);
    }
    assert forall|c: Text|
        (forall|k: int| 0 <= k < sets.len() ==> (#[trigger] sets[k]).0 != c) implies (
    #[trigger] as_map(made).contains_key(c) == (as_map(row).contains_key(c) && keep.names.contains(
        c,
    ))) && (as_map(made).contains_key(c) ==> as_map(made)[c] == as_map(row)[c]) by {
        if as_map(set).contains_key(c) {
            let i = choose|i: int|
                0 <= i < set.len() && #[trigger] names[i] == c && as_map(set)[c] == set[i].1;
            assert(sets[i].0 == c);
        }
        assert(!as_map(set).contains_key(c));
        assert(as_map(less(row, not_listed(keep))).contains_key(c) <==> as_map(row).contains_key(c)
            && !(not_listed(keep))(c));
    }
}

/// The two rows, the module's and the meaning's, are the same but for columns with no value.
proof fn lemma_same_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    sets: Seq<(Text, means_as::Term)>,
    keep: means_as::Naming,
    drop: means_as::Naming,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    types: Seq<Type>,
    vs: Seq<Fate<Value>>,
    few: Seq<Value>,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        names_plain(items_of(s)),
        forall|i: int| 0 <= i < items_of(s).len() ==> stays_well(t, #[trigger] items_of(s)[i]),
        in_order(row),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        reads_split(sets, keep.names, items_of(s), made, kept),
        vs.len() == sets.len(),
        few.len() == vs.len(),
        forall|k: int| 0 <= k < vs.len() ==> #[trigger] vs[k] == Ok::<Value, Stop>(few[k]),
    ensures
        ({
            let all = fates_of(row, items_of(s), types, kept, vs);
            let names = Seq::new(items_of(s).len(), |i: int| item_name(items_of(s)[i]));
            same_but_nulls(
                set_on(row, sets, Some(keep), drop, few),
                put_items(Map::empty(), Seq::empty(), names, all, names.len()),
            )
        }),
{
    let items = items_of(s);
    let all = fates_of(row, items, types, kept, vs);
    let names = Seq::new(items.len(), |i: int| item_name(items[i]));
    let a = set_on(row, sets, Some(keep), drop, few);
    let b = put_items(Map::empty(), Seq::empty(), names, all, names.len());
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(item_name(items[i]) != item_name(items[j]));
    }
    assert forall|i: int| 0 <= i < names.len() implies doubled(#[trigger] names[i]) == names[i] by {
        assert(doubled(item_name(items[i])) == item_name(items[i]));
    }
    lemma_row_put(names, all, names.len());
    lemma_sets_apart(sets, keep.names, items, made, kept);
    lemma_set_row(row, sets, keep, drop, few);
    lemma_split_sizes(sets, keep.names, items, made, kept);
    // Each column of an item, in both.
    assert forall|i: int| 0 <= i < names.len() implies {
        let c = #[trigger] names[i];
        &&& as_map(a).contains_key(c) ==> as_map(a)[c] == as_map(b)[c] || one(as_map(a)[c])
            == as_map(b)[c]
        &&& !as_map(a).contains_key(c) ==> one(as_map(b)[c]) is Missing && !c.contains('.')
    } by {
        let c = names[i];
        assert(as_map(b)[c] == all[i]->Ok_0);
        lemma_split_at(sets, keep.names, items, made, kept, i);
        if kept[i] {
            lemma_not_set(sets, keep.names, items, made, kept, i);
            assert(stays_well(t, items[i]));
            lemma_held(row, c);
        } else {
            let k = set_before(kept, i as nat) as int;
            assert(sets[k].0 == c);
            assert(vs[k] == Ok::<Value, Stop>(few[k]));
        }
    }
    assert forall|c: Text| #[trigger] as_map(a).contains_key(c) implies as_map(b).contains_key(c)
        && (as_map(a)[c] == as_map(b)[c] || one(as_map(a)[c]) == as_map(b)[c]) by {
        if exists|k: int| 0 <= k < sets.len() && (#[trigger] sets[k]).0 == c {
            let k = choose|k: int| 0 <= k < sets.len() && (#[trigger] sets[k]).0 == c;
            let i = lemma_set_for(sets, keep.names, items, made, kept, k);
            assert(names[i] == c);
        } else {
            assert(keep.names.contains(c));
            assert(from_item(items, kept, true, c)) by {
                reveal(reads_split);
            }
            let i = lemma_which_item(items, kept, true, c);
            assert(names[i] == c);
        }
    }
    assert forall|c: Text| #[trigger]
        as_map(b).contains_key(c) && !as_map(a).contains_key(c) implies one(as_map(b)[c]) is Missing
        && !c.contains('.') by {
        let i = choose|i: int|
            0 <= i < names.len() && #[trigger] names[i] == c && as_map(b)[c] == all[i]->Ok_0;
        assert(names[i] == c);
    }
}

/// A column that stays is not one that is set.
proof fn lemma_not_set(
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    i: int,
)
    requires
        all_own(of),
        reads_split(sets, stay, of, made, kept),
        0 <= i < kept.len(),
        kept[i],
    ensures
        forall|k: int| 0 <= k < sets.len() ==> (#[trigger] sets[k]).0 != item_name(of[i]),
{
    lemma_split_sizes(sets, stay, of, made, kept);
    assert forall|k: int| 0 <= k < sets.len() implies (#[trigger] sets[k]).0 != item_name(
        of[i],
    ) by {
        let j = lemma_set_for(sets, stay, of, made, kept, k);
        if sets[k].0 == item_name(of[i]) {
            lemma_one_item(of, i, j);
        }
    }
}

/// A `string` of the row that the module makes is there.
proof fn lemma_text_there(
    q: Asked,
    t: Tabled,
    here: Asked,
    items: Seq<Item>,
    row: Record,
    sets: Seq<(Text, means_as::Term)>,
    keep: means_as::Naming,
    drop: means_as::Naming,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    vs: Seq<Fate<Value>>,
    few: Seq<Value>,
    i: int,
)
    requires
        all_own(items),
        0 <= i < items.len(),
        stays_well(t, items[i]),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        q.names.contains(item_name(items[i])),
        doubled(item_name(items[i])) == item_name(items[i]),
        type_of(on_row(q, t, Seq::empty()), item_value(items[i])) == Type::Str,
        super::extended::always_there(meaning::value(here, item_value(items[i]))),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        reads_split(sets, keep.names, items, made, kept),
        vs.len() == sets.len(),
        few.len() == vs.len(),
        !kept[i] ==> {
            let v = vs[set_before(kept, i as nat) as int];
            &&& meaning::value(here, item_value(items[i]))(v)
            &&& v == Ok::<Value, Stop>(few[set_before(kept, i as nat) as int])
        },
    ensures
        as_map(set_on(row, sets, Some(keep), drop, few)).contains_key(item_name(items[i])),
        !(one(as_map(set_on(row, sets, Some(keep), drop, few))[item_name(items[i])]) is Missing),
{
    let c = item_name(items[i]);
    lemma_split_sizes(sets, keep.names, items, made, kept);
    lemma_sets_apart(sets, keep.names, items, made, kept);
    lemma_set_row(row, sets, keep, drop, few);
    lemma_split_at(sets, keep.names, items, made, kept, i);
    if kept[i] {
        assert(found(t.columns, c) == Some(Type::Str));
        lemma_not_set(sets, keep.names, items, made, kept, i);
        assert(meaning::kept_as(t.stored, c) == c);
        assert(as_map(row).contains_key(c) && !(one(as_map(row)[c]) is Missing));
        assert(keep.names.contains(c));
        let set = set_on(row, sets, Some(keep), drop, few);
        assert(as_map(set).contains_key(c));
        assert(as_map(set)[c] == as_map(row)[c]);
    } else {
        let k = set_before(kept, i as nat) as int;
        assert(sets[k].0 == c);
        assert(meaning::value(here, item_value(items[i]))(Ok(few[k])));
        assert(as_map(set_on(row, sets, Some(keep), drop, few))[sets[k].0] == few[k]);
    }
}

/// The columns of the row that the module makes are in order.
proof fn lemma_set_in_order(
    sets: Seq<(Text, means_as::Term)>,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    row: Record,
    keep: means_as::Naming,
    drop: means_as::Naming,
    few: Seq<Value>,
)
    requires
        all_own(items),
        reads_split(sets, keep.names, items, made, kept),
        in_order(row),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        few.len() == sets.len(),
    ensures
        in_order(set_on(row, sets, Some(keep), drop, few)),
{
    lemma_sets_apart(sets, keep.names, items, made, kept);
    lemma_set_row(row, sets, keep, drop, few);
}

/// The row that the module makes has the texts of its columns.
proof fn lemma_row_fits(
    q: Asked,
    t: Tabled,
    s: Stage,
    here: Asked,
    row: Record,
    sets: Seq<(Text, means_as::Term)>,
    keep: means_as::Naming,
    drop: means_as::Naming,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    vs: Seq<Fate<Value>>,
    few: Seq<Value>,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        names_plain(items_of(s)),
        forall|i: int| 0 <= i < items_of(s).len() ==> stays_well(t, #[trigger] items_of(s)[i]),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        covers_items(here, on_row(q, t, Seq::empty()), items_of(s)),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        reads_split(sets, keep.names, items_of(s), made, kept),
        vs.len() == sets.len(),
        few.len() == vs.len(),
        forall|k: int| 0 <= k < vs.len() ==> #[trigger] vs[k] == Ok::<Value, Stop>(few[k]),
        forall|i: int|
            0 <= i < kept.len() && !(#[trigger] kept[i]) ==> meaning::value(
                here,
                item_value(items_of(s)[i]),
            )(vs[set_before(kept, i as nat) as int]),
    ensures
        fits_row(q, after_stage(q, t, s), set_on(row, sets, Some(keep), drop, few)),
{
    let items = items_of(s);
    let u = after_stage(q, t, s);
    let a = set_on(row, sets, Some(keep), drop, few);
    lemma_made_columns(q, t, s);
    lemma_project_names(q, t, s);
    lemma_split_sizes(sets, keep.names, items, made, kept);
    lemma_set_in_order(sets, items, made, kept, row, keep, drop, few);
    assert forall|c: Text| #[trigger]
        found(u.columns, c) == Some(Type::Str) && q.names.contains(c) implies as_map(
        a,
    ).contains_key(meaning::kept_as(u.stored, c)) && !(one(
        as_map(a)[meaning::kept_as(u.stored, c)],
    ) is Missing) by {
        lemma_found_typed(u.columns, c, Type::Str);
        let i = choose|i: int|
            0 <= i < u.columns.len() && #[trigger] u.columns[i] == (c, Type::Str);
        assert(made_names(t.columns, s)[i] == item_name(items[i]));
        assert(item_types(q, t, s, items.len())[i] == Type::Str);
        assert(doubled(item_name(items[i])) == item_name(items[i]));
        assert(stays_well(t, items[i]));
        assert(super::extended::always_there(meaning::value(here, item_value(items[i]))));
        assert(!kept[i] ==> set_before(kept, i as nat) < vs.len()) by {
            lemma_split_at(sets, keep.names, items, made, kept, i);
        }
        lemma_text_there(q, t, here, items, row, sets, keep, drop, made, kept, vs, few, i);
    }
}

/// What each item came to is what it means there.
proof fn lemma_fates(
    q: Asked,
    t: Tabled,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Record>,
    i: int,
    here: Scope,
    types: Seq<Type>,
    k: int,
)
    requires
        all_own(items),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < of.len(),
        fits_row(q, t, of[i]),
        0 <= k < items.len(),
        stays_well(t, items[k]),
        covered(at_row(q, t, of, i), item_value(items[k])),
        reads_split(sets, stay, items, made, kept),
        means_term(made[k], at_row(q, t, of, i), w, here, item_value(items[k])),
        types.len() == items.len(),
        types[k] == type_of(at_row(q, t, of, i), item_value(items[k])),
    ensures
        ({
            let vs = set_fates(w, sets, here);
            let all = fates_of(of[i], items, types, kept, vs);
            &&& kept[k] ==> all[k] is Ok
            &&& !kept[k] ==> all[k] == vs[set_before(kept, k as nat) as int]
            &&& meaning::value(at_row(q, t, of, i), item_value(items[k]))(all[k])
        }),
{
    lemma_split_sizes(sets, stay, items, made, kept);
    lemma_split_at(sets, stay, items, made, kept, k);
    if kept[k] {
        lemma_left_is_meant(q, t, of, i, items[k]);
    } else {
        let m = set_before(kept, k as nat);
        lemma_one_fate(
            made[k],
            sets[m as int].1,
            item_value(items[k]),
            at_row(q, t, of, i),
            w,
            here,
            m,
        );
    }
}

/// The same of all of them.
proof fn lemma_all_fates(
    q: Asked,
    t: Tabled,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    of: Seq<Record>,
    i: int,
    here: Scope,
    types: Seq<Type>,
)
    requires
        all_own(items),
        forall|k: int| 0 <= k < items.len() ==> stays_well(t, #[trigger] items[k]),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < of.len(),
        fits_row(q, t, of[i]),
        covers_items(at_row(q, t, of, i), on_row(q, t, Seq::empty()), items),
        reads_split(sets, stay, items, made, kept),
        all_mean(made, at_row(q, t, of, i), w, here, items),
        types == Seq::new(items.len(), |k: int| type_of(at_row(q, t, of, i), item_value(items[k]))),
    ensures
        ({
            let vs = set_fates(w, sets, here);
            let all = fates_of(of[i], items, types, kept, vs);
            forall|k: int|
                0 <= k < items.len() ==> {
                    &&& meaning::value(at_row(q, t, of, i), item_value(items[k]))(#[trigger] all[k])
                    &&& !kept[k] ==> all[k] == vs[set_before(kept, k as nat) as int]
                }
        }),
{
    let at = at_row(q, t, of, i);
    let vs = set_fates(w, sets, here);
    let all = fates_of(of[i], items, types, kept, vs);
    lemma_split_sizes(sets, stay, items, made, kept);
    assert forall|k: int| 0 <= k < items.len() implies {
        &&& meaning::value(at, item_value(items[k]))(#[trigger] all[k])
        &&& !kept[k] ==> all[k] == vs[set_before(kept, k as nat) as int]
    } by {
        assert(stays_well(t, items[k]));
        assert(covered(at, item_value(items[k])));
        assert(means_term(made[k], at, w, here, item_value(items[k])));
        lemma_fates(q, t, items, made, kept, w, sets, stay, of, i, here, types, k);
    }
}

/// So they are what the stage's items may come to.
proof fn lemma_items_met(
    q: Asked,
    t: Tabled,
    s: Stage,
    of: Seq<Record>,
    i: int,
    all: Seq<Fate<Value>>,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        all.len() == items_of(s).len(),
        forall|k: int|
            0 <= k < all.len() ==> meaning::value(at_row(q, t, of, i), item_value(items_of(s)[k]))(
                #[trigger] all[k],
            ),
    ensures
        items_at(q, t, s, of, i, all),
{
    let items = items_of(s);
    let at = at_row(q, t, of, i);
    assert forall|k: int| 0 <= k < items.len() implies match items[k].gives {
        Gives::Named(_, Some(e)) => meaning::value(at, e)(#[trigger] all[k]),
        Gives::Unnamed(e) => meaning::value(at, e)(all[k]),
        _ => false,
    } by {
        assert(is_own(items[k]));
    }
}

/// The first of all the values of the items to stop is the first of those that are set.
proof fn lemma_same_stop(
    sets: Seq<(Text, means_as::Term)>,
    stay: Seq<Text>,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    row: Record,
    types: Seq<Type>,
    vs: Seq<Fate<Value>>,
)
    requires
        reads_split(sets, stay, items, made, kept),
        vs.len() == sets.len(),
    ensures
        ({
            let all = fates_of(row, items, types, kept, vs);
            match outcomes::in_order(vs) {
                Ok(few) => outcomes::in_order(all) is Ok,
                Err(stop) => outcomes::in_order(all) == Err::<Seq<Value>, Stop>(stop),
            }
        }),
{
    let all = fates_of(row, items, types, kept, vs);
    lemma_split_sizes(sets, stay, items, made, kept);
    lemma_between(vs, all, kept, kept.len());
    assert(outcomes::in_order(vs) == each(vs.len(), |k: int| vs[k]));
    assert(outcomes::in_order(all) == each(all.len(), |k: int| all[k]));
}

/// What the module makes of a row whose items came to these is what the stage does.
proof fn lemma_row_made(
    q: Asked,
    t: Tabled,
    s: Stage,
    at: Asked,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    sets: Seq<(Text, means_as::Term)>,
    keep: means_as::Naming,
    drop: means_as::Naming,
    row: Record,
    types: Seq<Type>,
    vs: Seq<Fate<Value>>,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        names_plain(items_of(s)),
        forall|i: int| 0 <= i < items_of(s).len() ==> stays_well(t, #[trigger] items_of(s)[i]),
        t.stored == Map::<Text, Text>::empty(),
        fits_row(q, t, row),
        covers_items(at, on_row(q, t, Seq::empty()), items_of(s)),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        reads_split(sets, keep.names, items_of(s), made, kept),
        vs.len() == sets.len(),
        forall|k: int|
            0 <= k < kept.len() && !(#[trigger] kept[k]) ==> meaning::value(
                at,
                item_value(items_of(s)[k]),
            )(vs[set_before(kept, k as nat) as int]),
    ensures
        match outcomes::in_order(vs) {
            Ok(few) => {
                let g = set_on(row, sets, Some(keep), drop, few);
                &&& is_made(
                    s,
                    Ok(seq![g]),
                    item_row(t, s, row, fates_of(row, items_of(s), types, kept, vs)),
                )
                &&& fits_row(q, after_stage(q, t, s), g)
            },
            Err(stop) => item_row(t, s, row, fates_of(row, items_of(s), types, kept, vs)) == Err::<
                Seq<Record>,
                Stop,
            >(stop),
        },
{
    let items = items_of(s);
    let all = fates_of(row, items, types, kept, vs);
    lemma_same_stop(sets, keep.names, items, made, kept, row, types, vs);
    let names = made_names(t.columns, s);
    lemma_project_names(q, t, s);
    assert(names =~= Seq::new(items.len(), |k: int| item_name(items[k])));
    if let Ok(few) = outcomes::in_order(vs) {
        let f = |k: int| vs[k];
        crate::told::lemma_each(vs.len(), f);
        assert forall|k: int| 0 <= k < vs.len() implies #[trigger] vs[k] == Ok::<Value, Stop>(
            few[k],
        ) by {
            assert(f(k) == Ok::<Value, Stop>(few[k]));
        }
        lemma_same_row(q, t, s, row, sets, keep, drop, made, kept, types, vs, few);
        lemma_row_fits(q, t, s, at, row, sets, keep, drop, made, kept, vs, few);
    }
}

/// What a `map` of a stage's items gives of one row is what the stage does.
proof fn lemma_one_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    keep: means_as::Naming,
    drop: means_as::Naming,
    rows: opentide_semantics::env::Table,
    i: int,
    here: Scope,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        names_plain(items_of(s)),
        forall|i: int| 0 <= i < items_of(s).len() ==> stays_well(t, #[trigger] items_of(s)[i]),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < rows.len(),
        fits_row(q, t, rows[i].row),
        covers_items(at_row(q, t, bare_rows(rows), i), on_row(q, t, Seq::empty()), items_of(s)),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        reads_split(sets, keep.names, items_of(s), made, kept),
        all_mean(made, at_row(q, t, bare_rows(rows), i), w, here, items_of(s)),
    ensures
        made_at(q, t, s, bare_rows(rows))(
            i,
            bared(mapped(w, sets, Some(keep), drop, rows[i], here)),
        ),
        bared(mapped(w, sets, Some(keep), drop, rows[i], here)) matches Ok(more) ==> forall|j: int|
            0 <= j < more.len() ==> fits_row(q, after_stage(q, t, s), #[trigger] more[j]),
{
    let of = bare_rows(rows);
    let row = rows[i].row;
    assert(of[i] == row);
    let items = items_of(s);
    let at = at_row(q, t, of, i);
    let vs = set_fates(w, sets, here);
    let types = Seq::new(items.len(), |k: int| type_of(at, item_value(items[k])));
    let all = fates_of(row, items, types, kept, vs);
    let g = bared(mapped(w, sets, Some(keep), drop, rows[i], here));
    lemma_split_sizes(sets, keep.names, items, made, kept);
    lemma_all_fates(q, t, items, made, kept, w, sets, keep.names, of, i, here, types);
    lemma_items_met(q, t, s, of, i, all);
    assert forall|k: int| 0 <= k < kept.len() && !(#[trigger] kept[k]) implies meaning::value(
        at,
        item_value(items[k]),
    )(vs[set_before(kept, k as nat) as int]) by {
        assert(all[k] == vs[set_before(kept, k as nat) as int]);
    }
    lemma_row_made(q, t, s, at, made, kept, sets, keep, drop, row, types, vs);
    if let Ok(few) = outcomes::in_order(vs) {
        assert(g->Ok_0 =~= seq![set_on(row, sets, Some(keep), drop, few)]);
    } else {
        reveal(is_made);
    }
    assert(is_made(s, g, item_row(t, s, of[i], all)));
    assert(made_at(q, t, s, of)(i, g)) by {
        assert(items_at(q, t, s, of, i, all) && is_made(s, g, item_row(t, s, of[i], all)));
    }
}

/// Rows that are made one by one as the stage does are what it allows of them.
proof fn lemma_rows_allowed(
    q: Asked,
    t: Tabled,
    s: Stage,
    of: Seq<Record>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        (t.may)(Ok(of)),
        forall|i: int| 0 <= i < of.len() ==> made_at(q, t, s, of)(i, #[trigger] pick(i)),
    ensures
        (after_stage(q, t, s).may)(each_row(of.len(), pick)),
{
    let g = each_row(of.len(), pick);
    lemma_made_columns(q, t, s);
    let one = made_at(q, t, s, of);
    assert(picks(of.len(), one, pick, g));
    assert(row_by_row(of.len(), one)(g));
    assert(made_rows(q, t, s)(of)(g));
    assert((t.may)(Ok::<Seq<Record>, Stop>(of)));
}

/// A stop of the rows before it is the stage's.
proof fn lemma_stop_allowed(q: Asked, t: Tabled, s: Stage, stop: Stop)
    requires
        s.is is Project,
        all_own(items_of(s)),
        (t.may)(Err(stop)),
    ensures
        (after_stage(q, t, s).may)(Err(stop)),
{
    lemma_made_columns(q, t, s);
    assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
}

/// A `map` whose terms come to what a stage's items mean gives what the stage allows, at one
/// place.
proof fn lemma_project_here(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Project,
        covers_project(q, t, items_of(s)),
        t.stored == Map::<Text, Text>::empty(),
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& keep matches Some(of) && of.like.len() == 0 && reads_split(
                set,
                of.names,
                items_of(s),
                made,
                kept,
            )
            &&& drop.names.len() == 0 && drop.like.len() == 0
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
    let u = after_stage(q, t, s);
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let named = keep->0;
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
                    lemma_one_row(q, t, s, made, kept, w, set, named, drop, rows, i, here);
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

/// What is set and what stays, as the module has it.
proof fn lemma_split_read(
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    sets: Seq<(Text, means_as::Term)>,
)
    requires
        split_so(set, stay, of, made, kept),
        sets.len() == set.len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] sets[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                sets[i].1,
            ),
    ensures
        reads_split(sets, stay.map_values(|n: String| n@), of, made, kept),
{
    reveal(split_so);
    reveal(reads_split);
    reveal(has_text);
    let names = stay.map_values(|n: String| n@);
    assert forall|i: int| 0 <= i < kept.len() implies if #[trigger] kept[i] {
        is_plain(of[i]) && names.contains(item_name(of[i]))
    } else {
        sets[set_before(kept, i as nat) as int].0 == item_name(of[i]) && says_term(
            made[i].0.formal(),
            sets[set_before(kept, i as nat) as int].1,
        )
    } by {
        if kept[i] {
            let j = choose|j: int| 0 <= j < stay.len() && (#[trigger] stay[j])@ == item_name(of[i]);
            assert(names[j] == item_name(of[i]));
        } else {
            lemma_set_before(kept, i as nat, kept.len());
        }
    }
    assert forall|name: Text| #[trigger] names.contains(name) implies from_item(
        of,
        kept,
        true,
        name,
    ) by {
        let j = choose|j: int| 0 <= j < names.len() && names[j] == name;
        assert(stay[j]@ == name);
    }
}

/// `project`: a `map` that sets the terms that the walk makes of its items and keeps the
/// columns that stay.
proof fn lemma_project(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    j: formal::Json,
    r: formal::Json,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Project,
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        covers_project(q, t, items_of(s)),
        gives(j, k.s.named(), q, t),
        split_so(set, stay, items_of(s), made, kept),
        is_node(
            r,
            "map"@,
            seq![("input"@, j), ("set"@, each_pair(set)), ("keep"@, each_name(stay))],
        ),
        super::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(r, after.s.named(), q, after_stage(q, t, s)),
{
    super::staged::lemma_more_named(j, k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let more = after_stage(q, t, s);
    let named = after.s.named();
    let items = items_of(s);
    let shape = on_row(q, t, Seq::empty());
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(more, at) implies #[trigger] gives_so(
        q,
        more,
        w,
        p,
        at,
    ) by {
        super::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
        lemma_projects(r, j, set, stay, p);
        if let means_as::Plan::Map { input, set: sets, keep, drop } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            lemma_split_read(set, stay, items, made, kept, sets);
            if let Ok(rows) = table(w, *input, at.part(0)) {
                let all = bare_rows(rows);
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
                    assert(covers_items(one, shape, items));
                    lemma_all_mean(k, row0, after, row1, items, made, one, shape, w, here);
                }
            }
            lemma_project_here(q, t, s, made, kept, w, p, at);
        }
    }
}

// ------------------------------------------------------------------ the step of the walk
/// Whether a table is one of these columns alone, some set and some as they were in another.
pub(in crate::kql) open spec fn is_alone(
    from: Table,
    to: Table,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    columns: Seq<(String, Type)>,
) -> bool {
    &&& is_node(
        to.plan.formal(),
        "map"@,
        seq![("input"@, from.plan.formal()), ("set"@, each_pair(set)), ("keep"@, each_name(stay))],
    )
    &&& known(to.columns@) == known(columns)
    &&& !to.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& typed_split(from.split@) ==> typed_split(to.split@)
}

/// The walk of covered items goes on, whatever rows there are, and gives each its type.
proof fn lemma_project_goes_on(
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
        covers_project(q, t, items_of(s)),
        sees(q, w),
        super::staged::all_apart(k.s.named()),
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

/// The columns that such items make are those of the table after the stage.
proof fn lemma_typed_columns(
    q: Asked,
    t: Tabled,
    s: Stage,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        typed_so(columns, items_of(s), made),
        forall|n: int|
            0 <= n < made.len() ==> (#[trigger] made[n]).1 == type_of(
                on_row(q, t, Seq::empty()),
                item_value(items_of(s)[n]),
            ),
    ensures
        after_stage(q, t, s).columns == known(columns),
        !after_stage(q, t, s).open,
        after_stage(q, t, s).stored == t.stored,
        after_stage(q, t, s).given == t.given,
{
    let of = items_of(s);
    lemma_made_columns(q, t, s);
    lemma_project_names(q, t, s);
    let more = columns_typed(made_names(t.columns, s), item_types(q, t, s, of.len()));
    assert(known(columns) =~= more) by {
        assert forall|i: int| 0 <= i < of.len() implies known(columns)[i] == #[trigger] more[i] by {
            assert(columns[i].0@ == item_name(of[i]) && columns[i].1 == made[i].1);
        }
    }
}

/// A `project` that is covered is one of such items.
proof fn lemma_stage_is_project(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Project,
        super::staged::covers_stage(q, t, s),
    ensures
        covers_project(q, t, items_of(s)),
        all_own(items_of(s)),
{
}

/// What such a `map` makes is the table after the stage.
proof fn lemma_projected_work(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    to: Table,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Project,
        all_own(items_of(s)),
        typed_so(columns, items_of(s), made),
        forall|n: int|
            0 <= n < made.len() ==> (#[trigger] made[n]).1 == type_of(
                on_row(q, t, Seq::empty()),
                item_value(items_of(s)[n]),
            ),
        goes_with(unbound(q), k, after),
        is_alone(from, to, set, stay, columns),
        at_work(k, from, q, t),
    ensures
        at_work(after, to, q, after_stage(q, t, s)),
{
    lemma_typed_columns(q, t, s, columns, made);
    super::staged::lemma_at_work_on(k, after, from, q, t);
}

/// A walk of the row of a table reads its rows.
proof fn lemma_reads_from(k: Kql, from: Table, row0: Row, q: Asked, t: Tabled)
    requires
        at_work(k, from, q, t),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
    ensures
        reads_table(k, row0, q, t),
        from.copies.keeps_none(),
        from.order@.len() == 0,
{
    super::sourced::lemma_at_hand(k, q);
}

/// What is left to say of a step that goes on.
proof fn lemma_carried(k: Kql, from: Table, after: Kql, to: Table, q: Asked, t: Tabled, u: Tabled)
    requires
        goes_with(unbound(q), k, after),
    ensures
        (had_room(k, after) ==> at_work(after, to, q, u) && (stands(k, from, q, t) ==> stands(
            after,
            to,
            q,
            u,
        ))) ==> carries(k, from, after, to, q, t, u),
{
}

/// The plan of such a `map` gives what the stage allows.
proof fn lemma_projected_stands(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    to: Table,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Project,
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        reads_table(k, row0, q, t),
        goes_with(unbound(q), k, after),
        had_room(k, after),
        covers_project(q, t, items_of(s)),
        stands(k, from, q, t),
        split_so(set, stay, items_of(s), made, kept),
        is_alone(from, to, set, stay, columns),
    ensures
        stands(after, to, q, after_stage(q, t, s)),
{
    lemma_project(
        k,
        row0,
        after,
        row1,
        s,
        set,
        stay,
        made,
        kept,
        from.plan.formal(),
        to.plan.formal(),
        q,
        t,
    );
}

/// The same of one table in one run.
proof fn lemma_projected_here(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        s.is is Project,
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        split_so(set, stay, items_of(s), made, kept),
        typed_so(columns, items_of(s), made),
        row1 == row0 && from.copies.keeps_none() && from.order@.len() == 0 ==> is_alone(
            from,
            to,
            set,
            stay,
            columns,
        ),
        at_work(k, from, q, t),
        sees(q, w),
        super::staged::covers_stage(q, t, s),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    lemma_stage_is_project(q, t, s);
    lemma_reads_from(k, from, row0, q, t);
    lemma_project_goes_on(k, row0, after, row1, s, made, q, w, t);
    lemma_carried(k, from, after, to, q, t, after_stage(q, t, s));
    if had_room(k, after) {
        lemma_projected_work(k, from, after, s, set, stay, columns, made, to, q, t);
        if stands(k, from, q, t) {
            lemma_projected_stands(
                k,
                from,
                row0,
                after,
                row1,
                s,
                set,
                stay,
                columns,
                made,
                kept,
                to,
                q,
                t,
            );
        }
    }
}

/// What the lowering of `project` makes is a `map` of the table it had.
pub(in crate::kql) proof fn lemma_projected(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Item>,
    set: Seq<(String, Term)>,
    stay: Seq<String>,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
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
        split_so(set, stay, of, made, kept),
        typed_so(columns, of, made),
        row1 == row0 && from.copies.keeps_none() && from.order@.len() == 0 ==> is_alone(
            from,
            to,
            set,
            stay,
            columns,
        ),
    ensures
        walks_project(k, from, after, to, of),
{
    assert forall|s: Stage|
        (s.is matches Does::Project(items) && items@ == of) implies #[trigger] walks_stage(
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
            lemma_projected_here(
                k,
                from,
                row0,
                after,
                row1,
                s,
                set,
                stay,
                columns,
                made,
                kept,
                to,
                q,
                w,
                t,
            );
        }
    }
}

/// A column of numbers by its name alone is covered, of any table that has it and whose
/// columns of texts no row has to have.
proof fn check_a_column_is_covered(q: Asked, t: Tabled, it: Item, e: Expr, name: Text)
    requires
        it.gives matches Gives::Unnamed(value) && value == e,
        e.says matches Says::Name(n) && n.text@ == name && n.stands is Nothing,
        doubled(name) == name && !name.contains('.'),
        found(t.columns, name) == Some(Type::Long),
        forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str) || !q.names.contains(c),
    ensures
        covers_project(q, t, seq![it]),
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
