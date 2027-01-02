//! An `mv-apply` that ends in a `project` (#5243): its stages of `where` and `extend`, and after
//! them the items of the `project` set beside the row as an `extend` would, give the rows that
//! `mv-apply` gives once the columns are dropped that the `project` leaves out: the lists, the
//! index and those that the stages made ([`dropped`]).
//!
//! [`lemma_projected_row`] says it of the rows that one row expands to, and
//! [`lemma_projected_allows`] of all rows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, each_row};
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, with};
use vstd::prelude::*;

use super::applied_plan::{covers_added, covers_adds, covers_applied, covers_list};
use super::applied_rows::{
    fits, lemma_applied_stages, lemma_from, lemma_made, lemma_one_step, lemma_parts, lemma_types,
    run, said_of, stage_at, table_of,
};
use super::applied_sparse::{dotless, lemma_alike_padded, lemma_put, padded, plain_columns};
use super::applied_where::{
    adds_only, covers_pipeline, is_added, lemma_each_all, lemma_same_shape_after,
};
use super::computed::covers_computed;
use super::extended::{all_new, covers_extend, is_new, item_name, may_be_column};
use super::meaning::tables::expanded::{
    applied, applied_stages, applies, apply_at, apply_rows, expand_at, expanded, expands,
    expansion, given_back, is_listed, list_key, list_name, list_values, listed_columns, listed_row,
    merged, names_once, outcomes, rows_expanded, stages_of, sub_table,
};
use super::meaning::tables::named::{
    apart, first_names, gives_many, is_named, item_row, items_at, items_of, made_at, made_names,
    made_rows, put_items, refuses_items, same_but_named, same_but_nulls, untyped,
};
use super::meaning::tables::rows::{
    alike, alike_rows, exactly, has_column, picks, read_as, set_column, then,
};
use super::meaning::tables::shapes::{columns_typed, item_types, set_columns};
use super::meaning::{Asked, Tabled, kept_as};
use super::spread::covers_expand;
use super::staged::{after_stage, after_stages};
use super::tree::{Does, Expand, Gives, Item, Stage};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
use crate::told::applied::{lemma_keys, lemma_less_map, lemma_with_in_order, lemma_with_map, less};

verus! {

// ------------------------------------------------------------------ what goes
/// Whether one of the items gives a column of this name.
pub(in crate::kql) open spec fn given(items: Seq<Item>, name: Text) -> bool {
    exists|j: int| 0 <= j < items.len() && item_name(#[trigger] items[j]) == name
}

/// Whether one of the stages is an `extend` that gives a column of this name.
pub(in crate::kql) open spec fn added(adds: Seq<Stage>, name: Text) -> bool {
    exists|k: int|
        0 <= k < adds.len() && ((#[trigger] adds[k]).is matches Does::Extend(items) && given(
            items@,
            name,
        ))
}

/// Whether the expansion or a stage before the `project` sets a column of this name.
pub(in crate::kql) open spec fn touched(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    name: Text,
) -> bool {
    ||| is_listed(t, x, name)
    ||| (x.index matches Some(index) && index@ == name)
    ||| added(adds, name)
}

/// The names that go: the lists, the index and those that the stages made, each unless the
/// `project` gives it.
pub(in crate::kql) open spec fn dropped(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
) -> spec_fn(Text) -> bool {
    |name: Text| touched(t, x, adds, name) && !given(items, name)
}

/// The rows without the columns of these names.
pub(in crate::kql) open spec fn without(rows: Seq<Record>, gone: spec_fn(Text) -> bool) -> Seq<
    Record,
> {
    rows.map_values(|r: Record| less(r, gone))
}

// ------------------------------------------------------------------ what it needs
/// Whether each stage is a `where`, or an `extend` of new names, no two of one.
pub(in crate::kql) open spec fn adds_new(adds: Seq<Stage>) -> bool {
    forall|k: int|
        0 <= k < adds.len() ==> match (#[trigger] adds[k]).is {
            Does::Where(Some(_)) => true,
            Does::Extend(items) => all_new(items@),
            _ => false,
        }
}

/// Whether each name that is set is kept as it is written and has no `.`.
pub(in crate::kql) open spec fn plain_names(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
) -> bool {
    forall|name: Text|
        #![trigger kept_as(Map::empty(), name)]
        #![trigger doubled(name)]
        touched(t, x, adds, name) || given(items, name) ==> doubled(name) == name && dotless(name)
}

/// Whether no row of the table has a value under a name that goes and is no list's: such a row
/// would keep it, as `mv-apply` does.
pub(in crate::kql) open spec fn holds_no(
    t: Tabled,
    x: Expand,
    gone: spec_fn(Text) -> bool,
) -> bool {
    forall|rows: Seq<Record>, i: int, name: Text|
        (t.may)(Ok(rows)) && 0 <= i < rows.len() && gone(name) && !is_listed(t, x, name)
            && #[trigger] as_map(rows[i]).contains_key(name) ==> as_map(rows[i])[name]
            == Value::Missing
}

/// What is needed of an `mv-apply` `s` whose stages are `adds` and then the `project` `p`, and
/// of the `extend` `e` of the same items.
pub(in crate::kql) open spec fn projects(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    p: Stage,
    e: Stage,
) -> bool {
    &&& s.is matches Does::Apply(y, stages, _) && y == x && stages@ == adds.push(p)
    &&& p.is matches Does::Project(of) && of@ == items
    &&& e.is matches Does::Extend(of) && of@ == items
    &&& all_new(items)
    &&& adds_new(adds)
    &&& fits(q, t, s, adds.push(e))
    &&& t.stored == Map::<Text, Text>::empty()
    &&& plain_names(t, x, adds, items)
    &&& holds_no(t, x, dropped(t, x, adds, items))
}

// ------------------------------------------------------------------ what is covered
/// The stages before the last one.
pub(in crate::kql) open spec fn adds_of(stages: Seq<Stage>) -> Seq<Stage> {
    stages.drop_last()
}

/// Whether a name that the `project` gives and something before it sets is a column of the
/// table: the code keeps such a column in its place, and any other it would put elsewhere
/// than `mv-apply` does.
pub(in crate::kql) open spec fn given_in_place(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
) -> bool {
    forall|name: Text|
        #![trigger touched(t, x, adds, name)]
        touched(t, x, adds, name) && given(items, name) ==> has_column(t.columns, name)
}

/// Whether neither a stage nor the index sets a column of the table's name: it would go, and
/// `mv-apply` keeps it.
pub(in crate::kql) open spec fn adds_apart(t: Tabled, x: Expand, adds: Seq<Stage>) -> bool {
    &&& forall|name: Text| #[trigger] added(adds, name) ==> !has_column(t.columns, name)
    &&& x.index matches Some(index) ==> !has_column(t.columns, index@)
}

/// Whether the proof covers an `mv-apply` of `where`, `extend` and then one `project`: what it
/// asks of the same with an `extend` of the items, `e`, in the place of the `project`, what
/// `mv-expand` of the lists asks, that the stages are covered, and that what is set can be
/// dropped.
pub(in crate::kql) open spec fn covers_applied_projected(q: Asked, t: Tabled, s: Stage) -> bool {
    s.is matches Does::Apply(x, stages, _) && stages@.len() > 0 && (
    stages@.last().is matches Does::Project(of) && {
        let adds = adds_of(stages@);
        let e = Stage { is: Does::Extend(of), at: stages@.last().at };
        let u = expanded(q, t, s);
        &&& covers_pipeline(q, t, s, x, adds.push(e))
        &&& covers_expand(q, t, x) || covers_computed(q, t, x)
        &&& covers_adds(q, u, adds)
        &&& covers_extend(q, after_stages(q, u, adds, adds.len()), of@)
        &&& plain_names(t, x, adds, of@)
        &&& holds_no(t, x, dropped(t, x, adds, of@))
        &&& given_in_place(t, x, adds, of@)
        &&& adds_apart(t, x, adds)
    })
}

/// What is covered meets what the theorem of the rows asks.
pub(in crate::kql) proof fn lemma_projected_premises(q: Asked, t: Tabled, s: Stage)
    requires
        covers_applied_projected(q, t, s),
    ensures
        !t.open,
        s.is matches Does::Apply(x, stages, _) && (stages@.last().is matches Does::Project(of)
            && projects(
            q,
            t,
            s,
            x,
            adds_of(stages@),
            of@,
            stages@.last(),
            Stage { is: Does::Extend(of), at: stages@.last().at },
        )),
{
    if let Does::Apply(x, stages, _) = s.is {
        let p = stages@.last();
        let adds = adds_of(stages@);
        assert(stages@ =~= adds.push(p));
        if let Does::Project(of) = p.is {
            let e = Stage { is: Does::Extend(of), at: p.at };
            let u = expanded(q, t, s);
            assert(fits(q, t, s, adds.push(e)));
            assert(adds_new(adds)) by {
                assert forall|k: int| 0 <= k < adds.len() implies match (#[trigger] adds[k]).is {
                    Does::Where(Some(_)) => true,
                    Does::Extend(items) => all_new(items@),
                    _ => false,
                } by {
                    assert(covers_added(q, after_stages(q, u, adds, k as nat), adds[k]));
                }
            }
        }
    }
}

// ------------------------------------------------------------------ the names of the items
/// The names of some items.
pub(in crate::kql) open spec fn names_of(items: Seq<Item>) -> Seq<Text> {
    items.map_values(|it: Item| item_name(it))
}

proof fn lemma_first_names(
    columns: Seq<(Text, Type)>,
    counted: Seq<(Text, Type)>,
    items: Seq<Item>,
    n: nat,
)
    requires
        all_new(items),
        n <= items.len(),
    ensures
        first_names(columns, counted, items, n) == names_of(items).take(n as int),
    decreases n,
{
    if 0 < n {
        lemma_first_names(columns, counted, items, (n - 1) as nat);
        assert(is_new(items[n - 1]));
        assert(names_of(items).take(n - 1).push(item_name(items[n - 1])) =~= names_of(items).take(
            n as int,
        ));
    } else {
        assert(names_of(items).take(0) =~= Seq::<Text>::empty());
    }
}

proof fn lemma_apart(names: Seq<Text>, n: nat)
    requires
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
        n <= names.len(),
    ensures
        apart(names, n) == names.take(n as int),
    decreases n,
{
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_apart(names, m);
        let done = untyped(names.take(m as int));
        assert(!has_column(done, names[n - 1])) by {
            assert forall|i: int| 0 <= i < done.len() implies (#[trigger] done[i]).0 != names[n
                - 1] by {
                assert(names[i] != names[n - 1]);
            }
        }
        assert(names.take(m as int).push(names[n - 1]) =~= names.take(n as int));
    } else {
        assert(names.take(0) =~= Seq::<Text>::empty());
    }
}

/// A stage of new names makes them, and Kusto takes it.
pub(in crate::kql) proof fn lemma_names(columns: Seq<(Text, Type)>, s: Stage, items: Seq<Item>)
    requires
        (s.is matches Does::Extend(of) && of@ == items) || (s.is matches Does::Project(of) && of@
            == items),
        all_new(items),
    ensures
        made_names(columns, s) == names_of(items),
        !refuses_items(columns, s),
        !gives_many(s),
{
    let names = names_of(items);
    assert(items_of(s) == items);
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(item_name(items[i]) != item_name(items[j]));
    }
    lemma_first_names(columns, columns, items, items.len());
    lemma_first_names(columns, Seq::empty(), items, items.len());
    assert(names.take(items.len() as int) =~= names);
    lemma_apart(names, names.len());
    assert(made_names(columns, s) == names);
    assert forall|k: int| 0 <= k < items.len() implies is_new(#[trigger] items[k]) by {}
}

// ------------------------------------------------------------------ rows but for some names
/// Whether `made` is `row` but under names that `set` says.
spec fn but_for(row: Record, made: Record, set: spec_fn(Text) -> bool) -> bool {
    forall|name: Text|
        #![trigger as_map(made).contains_key(name)]
        !set(name) ==> as_map(made).contains_key(name) == as_map(row).contains_key(name) && (as_map(
            made,
        ).contains_key(name) ==> as_map(made)[name] == as_map(row)[name])
}

spec fn each_but_for(row: Record, rows: Seq<Record>, set: spec_fn(Text) -> bool) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> but_for(row, #[trigger] rows[i], set)
}

proof fn lemma_but_with(row: Record, made: Record, set: spec_fn(Text) -> bool, name: Text, v: Value)
    requires
        but_for(row, made, set),
        set(name),
    ensures
        but_for(row, with(made, name, v), set),
{
    lemma_with_map(made, name, v);
    assert forall|other: Text|
        #![trigger as_map(with(made, name, v)).contains_key(other)]
        !set(other) implies as_map(with(made, name, v)).contains_key(other) == as_map(
        row,
    ).contains_key(other) && (as_map(with(made, name, v)).contains_key(other) ==> as_map(
        with(made, name, v),
    )[other] == as_map(row)[other]) by {
        let had = as_map(made).contains_key(other);
        assert(other != name);
    }
}

/// A row with items set: theirs under their names, and under any other what it had.
proof fn lemma_items(into: Record, names: Seq<Text>, vs: Seq<Fate<Value>>, n: nat)
    requires
        n <= names.len(),
        n <= vs.len(),
        forall|i: int|
            0 <= i < names.len() ==> kept_as(Map::empty(), #[trigger] names[i]) == names[i],
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        forall|i: int|
            0 <= i < n ==> as_map(put_items(Map::empty(), into, names, vs, n)).contains_key(
                #[trigger] names[i],
            ) && as_map(put_items(Map::empty(), into, names, vs, n))[names[i]] == vs[i]->Ok_0,
        forall|name: Text|
            #![trigger as_map(put_items(Map::empty(), into, names, vs, n)).contains_key(name)]
            (forall|i: int| 0 <= i < n ==> #[trigger] names[i] != name) ==> {
                let put = as_map(put_items(Map::empty(), into, names, vs, n));
                &&& put.contains_key(name) == as_map(into).contains_key(name)
                &&& put.contains_key(name) ==> put[name] == as_map(into)[name]
            },
    decreases n,
{
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_items(into, names, vs, m);
        let before = put_items(Map::empty(), into, names, vs, m);
        let last = names[n - 1];
        let v = vs[n - 1]->Ok_0;
        assert(kept_as(Map::empty(), names[n - 1]) == last);
        let after = put_items(Map::empty(), into, names, vs, n);
        assert(after == with(before, last, v));
        lemma_with_map(before, last, v);
        assert forall|i: int| 0 <= i < n implies as_map(after).contains_key(#[trigger] names[i])
            && as_map(after)[names[i]] == vs[i]->Ok_0 by {
            if i < m {
                assert(names[i] != names[n - 1]);
            }
        }
        assert forall|name: Text|
            #![trigger as_map(after).contains_key(name)]
            (forall|i: int| 0 <= i < n ==> #[trigger] names[i] != name) implies {
            &&& as_map(after).contains_key(name) == as_map(into).contains_key(name)
            &&& as_map(after).contains_key(name) ==> as_map(after)[name] == as_map(into)[name]
        } by {
            assert(names[n - 1] != name);
            let had = as_map(before).contains_key(name);
        }
    }
}

// ------------------------------------------------------------------ the expansion and `adds`
proof fn lemma_listed_but(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        plain_names(t, x, adds, items),
        k <= x.lists@.len(),
    ensures
        but_for(row, listed_row(t, x, row, cs, j, k), |name: Text| touched(t, x, adds, name)),
    decreases k,
{
    if 0 < k {
        let m = (k - 1) as nat;
        lemma_listed_but(t, x, adds, items, row, cs, j, m);
        if let Some(name) = list_name(t, x.lists@[k - 1].0) {
            assert(is_listed(t, x, name)) by {
                assert(list_name(t, x.lists@[k - 1].0) == Some(name));
            }
            assert(kept_as(Map::empty(), name) == name);
            lemma_but_with(
                row,
                listed_row(t, x, row, cs, j, m),
                |name: Text| touched(t, x, adds, name),
                name,
                cs[k - 1][j]->Ok_0,
            );
        }
    }
}

/// Each row that a row expands to is that row but for its lists and its index.
proof fn lemma_expansion_but(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    row: Record,
    r: Seq<Record>,
)
    requires
        s.is matches Does::Apply(y, _, _) && y == x,
        expands(q, t, s, row, Ok(r)),
        t.stored == Map::<Text, Text>::empty(),
        plain_names(t, x, adds, items),
        names_once(t.columns, x),
        x.index is None,
    ensures
        each_but_for(row, r, |name: Text| touched(t, x, adds, name)),
{
    let set = |name: Text| touched(t, x, adds, name);
    let n = x.lists@.len();
    let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        list_values(q, t, s, row, vs) && #[trigger] expansion(q, t, x, row, vs, cs, Ok(r));
    let f = rows_expanded(t, x, row, cs, n);
    let p = |m: Record| but_for(row, m, set);
    assert forall|j: int| 0 <= j implies (#[trigger] f(j) matches Ok(s) ==> s.len() == 1 && p(
        s[0],
    )) by {
        lemma_listed_but(t, x, adds, items, row, cs, j, n);
    }
    let many = choose|many: nat| Ok::<Seq<Record>, Stop>(r) == #[trigger] each_row(many, f);
    assert forall|j: int| 0 <= j < many implies (#[trigger] f(j) matches Ok(s) ==> forall|i: int|
        0 <= i < s.len() ==> p(#[trigger] s[i])) by {}
    lemma_each_all(many, f, p);
}

/// What an `extend` of new names makes of a row that is `row` but for what is set is so too,
/// where its names are set ones.
proof fn lemma_extended_but(
    q: Asked,
    c: Tabled,
    st: Stage,
    of: Seq<Item>,
    rows: Seq<Record>,
    j: int,
    row: Record,
    set: spec_fn(Text) -> bool,
    g: Fate<Seq<Record>>,
)
    requires
        st.is matches Does::Extend(items) && items@ == of,
        all_new(of),
        c.stored == Map::<Text, Text>::empty(),
        made_at(q, c, st, rows)(j, g),
        but_for(row, rows[j], set),
        forall|name: Text| #[trigger]
            given(of, name) ==> set(name) && kept_as(Map::empty(), name) == name,
    ensures
        g matches Ok(out) ==> each_but_for(row, out, set),
{
    let names = names_of(of);
    lemma_names(c.columns, st, of);
    let vs = choose|vs: Seq<Fate<Value>>|
        items_at(q, c, st, rows, j, vs) && super::meaning::tables::named::is_made(
            st,
            g,
            #[trigger] item_row(c, st, rows[j], vs),
        );
    if let Ok(out) = g {
        assert forall|i: int| 0 <= i < names.len() implies set(#[trigger] names[i]) && kept_as(
            Map::empty(),
            names[i],
        ) == names[i] by {
            assert(item_name(of[i]) == names[i]);
            assert(given(of, names[i]));
        }
        assert forall|i: int, h: int| 0 <= i < h < names.len() implies #[trigger] names[i]
            != #[trigger] names[h] by {
            assert(item_name(of[i]) != item_name(of[h]));
        }
        lemma_items(rows[j], names, vs, names.len());
        let made = put_items(Map::empty(), rows[j], names, vs, names.len());
        assert(item_row(c, st, rows[j], vs)->Ok_0 =~= seq![made]);
        let got = out[0];
        assert(out =~= seq![got]);
        assert(got == made || same_but_named(of, got, made));
        assert forall|name: Text|
            #![trigger as_map(got).contains_key(name)]
            !set(name) implies as_map(got).contains_key(name) == as_map(row).contains_key(name) && (
        as_map(got).contains_key(name) ==> as_map(got)[name] == as_map(row)[name]) by {
            assert forall|i: int| 0 <= i < names.len() implies #[trigger] names[i] != name by {
                assert(set(names[i]));
            }
            assert(!is_named(of, name)) by {
                if is_named(of, name) {
                    let k = choose|k: int|
                        0 <= k < of.len() && ((#[trigger] of[k]).gives matches Gives::Named(n, _)
                            && n@ == name);
                    assert(item_name(of[k]) == names[k]);
                }
            }
            assert(as_map(made).contains_key(name) == as_map(rows[j]).contains_key(name));
            let had = as_map(rows[j]).contains_key(name);
        }
    }
}

/// The stages of `adds` leave each row but for what is set, and the table keeping names as
/// they are.
proof fn lemma_adds_but(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    of: Seq<Stage>,
    row: Record,
    r: Seq<Record>,
    n: nat,
    g: Fate<Seq<Record>>,
)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        adds_new(adds),
        plain_names(t, x, adds, items),
        t.stored == Map::<Text, Text>::empty(),
        n <= adds.len() < of.len(),
        forall|k: int| 0 <= k < adds.len() ==> #[trigger] of[k] == adds[k],
        each_but_for(row, r, |name: Text| touched(t, x, adds, name)),
        run(q, t, x, of, n, r)(g),
    ensures
        table_of(q, t, x, of, n).stored == Map::<Text, Text>::empty(),
        g matches Ok(m) ==> each_but_for(row, m, |name: Text| touched(t, x, adds, name)),
    decreases n,
{
    let set = |name: Text| touched(t, x, adds, name);
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_one_step(q, t, s, x, of, exactly(Ok(r)), n, g);
        let before = choose|before: Fate<Seq<Record>>| #[trigger]
            run(q, t, x, of, k, r)(before) && super::applied_rows::step_of(
                q,
                t,
                x,
                of,
                k,
                before,
                g,
            );
        lemma_adds_but(q, t, s, x, adds, items, of, row, r, k, before);
        let c = table_of(q, t, x, of, k);
        let st = of[k as int];
        assert(st == adds[k as int]);
        assert(table_of(q, t, x, of, n) == after_stage(q, c, st));
        if let Ok(rows) = before {
            let at = stage_at(q, c, st)(rows);
            let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                picks(rows.len(), at, pick, g);
            let p = |m: Record| but_for(row, m, set);
            assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] pick(j) matches Ok(out)
                ==> forall|i: int| 0 <= i < out.len() ==> p(#[trigger] out[i])) by {
                assert(at(j, pick(j)));
                assert(but_for(row, rows[j], set));
                match st.is {
                    Does::Where(Some(w)) => {},
                    Does::Extend(of_items) => {
                        assert forall|name: Text| #[trigger] given(of_items@, name) implies set(
                            name,
                        ) && kept_as(Map::empty(), name) == name by {
                            assert(added(adds, name));
                        }
                        lemma_extended_but(q, c, st, of_items@, rows, j, row, set, pick(j));
                    },
                    _ => {},
                }
            }
            lemma_each_all(rows.len(), pick, p);
        }
    }
}

// ------------------------------------------------------------------ one row of items
/// The row that `mv-apply` gives of the items alone is the one that has them beside, without
/// what goes.
proof fn lemma_merged_less(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    sub: Tabled,
    row: Record,
    base: Record,
    vs: Seq<Fate<Value>>,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        !sub.open,
        sub.columns.len() == items.len(),
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] sub.columns[i]).0 == names_of(items)[i],
        all_new(items),
        vs.len() == items.len(),
        plain_names(t, x, adds, items),
        but_for(row, base, |name: Text| touched(t, x, adds, name)),
        forall|name: Text|
            dropped(t, x, adds, items)(name) && !is_listed(t, x, name) && #[trigger] as_map(
                row,
            ).contains_key(name) ==> as_map(row)[name] == Value::Missing,
    ensures
        padded(
            merged(
                t,
                x,
                sub,
                row,
                put_items(Map::empty(), Seq::empty(), names_of(items), vs, items.len()),
            ),
            less(
                put_items(Map::empty(), base, names_of(items), vs, items.len()),
                dropped(t, x, adds, items),
            ),
        ),
{
    let names = names_of(items);
    let count = items.len();
    let gone = dropped(t, x, adds, items);
    let lists = list_key(t, x);
    assert forall|i: int| 0 <= i < names.len() implies given(items, #[trigger] names[i]) && kept_as(
        Map::empty(),
        names[i],
    ) == names[i] && dotless(names[i]) by {
        assert(item_name(items[i]) == names[i]);
        assert(given(items, names[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(item_name(items[i]) != item_name(items[j]));
    }
    assert(plain_columns(sub.columns)) by {
        assert forall|i: int| 0 <= i < sub.columns.len() implies doubled(
            #[trigger] sub.columns[i].0,
        ) == sub.columns[i].0 && dotless(sub.columns[i].0) by {
            assert(sub.columns[i].0 == names[i]);
            assert(given(items, names[i]));
        }
    }
    assert forall|name: Text| #[trigger] lists(name) == is_listed(t, x, name) by {
        if lists(name) {
            let k = choose|k: int|
                0 <= k < x.lists@.len() && (list_name(t, (#[trigger] x.lists@[k]).0) matches Some(
                    of,
                ) && kept_as(t.stored, of) == name);
            let of = list_name(t, x.lists@[k].0)->Some_0;
            assert(is_listed(t, x, of));
            assert(kept_as(Map::empty(), of) == of);
        }
        if is_listed(t, x, name) {
            let k = choose|k: int|
                0 <= k < x.lists@.len() && list_name(t, (#[trigger] x.lists@[k]).0) == Some(name);
            assert(kept_as(Map::empty(), name) == name);
        }
    }
    let alone = put_items(Map::empty(), Seq::empty(), names, vs, count);
    let beside = put_items(Map::empty(), base, names, vs, count);
    lemma_items(Seq::empty(), names, vs, count);
    lemma_items(base, names, vs, count);
    let kept = less(row, lists);
    lemma_less_map(row, lists);
    lemma_less_map(beside, gone);
    lemma_put(t, sub, kept, alone, count);
    let out = super::meaning::tables::expanded::put_columns(t, sub, kept, alone, count);
    assert(merged(t, x, sub, row, alone) == out);
    let want = less(beside, gone);
    assert forall|key: Text|
        {
            &&& as_map(want).contains_key(key) ==> #[trigger] as_map(out).contains_key(key)
                && as_map(out)[key] == as_map(want)[key]
            &&& as_map(out).contains_key(key) && !as_map(want).contains_key(key) ==> as_map(
                out,
            )[key] == Value::Missing && dotless(key)
        } by {
        let had = as_map(out).contains_key(key);
        let has = as_map(beside).contains_key(key);
        let wanted = as_map(want).contains_key(key);
        if given(items, key) {
            let i = choose|i: int| 0 <= i < items.len() && item_name(#[trigger] items[i]) == key;
            assert(names[i] == key);
            assert(sub.columns[i].0 == key);
            assert(!gone(key));
            assert(as_map(alone).contains_key(names[i]));
            assert(as_map(beside).contains_key(names[i]));
            assert(column(Value::Map(alone), key) == vs[i]->Ok_0) by {
                reveal(column);
                lemma_keys(alone, key);
            }
        } else {
            assert forall|i: int| 0 <= i < count implies #[trigger] names[i] != key by {
                assert(given(items, names[i]));
            }
            assert forall|i: int| 0 <= i < count implies (#[trigger] sub.columns[i]).0 != key by {
                assert(sub.columns[i].0 == names[i]);
            }
            let in_base = as_map(base).contains_key(key);
            let in_row = as_map(row).contains_key(key);
            let listed = lists(key);
            if touched(t, x, adds, key) {
                assert(gone(key));
                if as_map(out).contains_key(key) {
                    assert(!is_listed(t, x, key));
                    assert(kept_as(Map::empty(), key) == key);
                }
            } else {
                assert(!is_listed(t, x, key));
            }
        }
    }
    assert(padded(out, want));
}

/// The values that a row has under some names, null where it has none.
spec fn values_in(r: Record, names: Seq<Text>) -> Seq<Fate<Value>> {
    Seq::new(
        names.len(),
        |k: int|
            Ok(
                if as_map(r).contains_key(names[k]) {
                    as_map(r)[names[k]]
                } else {
                    Value::Missing
                },
            ),
    )
}

/// The row of some items alone that is left of a row with them.
spec fn row_left(made: Fate<Seq<Record>>, names: Seq<Text>) -> Fate<Seq<Record>> {
    match made {
        Err(stop) => Err(stop),
        Ok(got) => Ok(seq![items_left(got[0], names)]),
    }
}

/// The same of a record.
spec fn items_left(got: Record, names: Seq<Text>) -> Record {
    put_items(Map::empty(), Seq::empty(), names, values_in(got, names), names.len())
}

/// Columns set in a row whose columns are in order leave them in order.
proof fn lemma_items_in_order(into: Record, names: Seq<Text>, vs: Seq<Fate<Value>>, n: nat)
    requires
        in_order(into),
    ensures
        in_order(put_items(Map::empty(), into, names, vs, n)),
    decreases n,
{
    if 0 < n <= names.len() && n <= vs.len() {
        let m = (n - 1) as nat;
        lemma_items_in_order(into, names, vs, m);
        let before = put_items(Map::empty(), into, names, vs, m);
        lemma_with_in_order(before, kept_as(Map::empty(), names[n - 1]), vs[n - 1]->Ok_0);
    }
}

/// An `extend` may leave a column as the row has it. Then the row of the items alone that the
/// `project` gives has that value too: it is one that the `project` may give, and the row of the
/// `extend` is the expanded one with the values of it.
#[verifier::spinoff_prover]
proof fn lemma_values_left(items: Seq<Item>, base: Record, vs: Seq<Fate<Value>>, got: Record)
    requires
        all_new(items),
        vs.len() == items.len(),
        forall|i: int| 0 <= i < items.len() ==> dotless(#[trigger] names_of(items)[i]),
        ({
            let made = put_items(Map::empty(), base, names_of(items), vs, items.len());
            got == made || same_but_named(items, got, made)
        }),
    ensures
        ({
            let (names, n) = (names_of(items), items.len());
            let left = values_in(got, names);
            &&& same_but_nulls(
                put_items(Map::empty(), Seq::empty(), names, left, n),
                put_items(Map::empty(), Seq::empty(), names, vs, n),
            )
            &&& padded(put_items(Map::empty(), base, names, left, n), got)
        }),
{
    let (names, n) = (names_of(items), items.len());
    let left = values_in(got, names);
    let none = Seq::<(Text, Value)>::empty();
    assert forall|i: int| 0 <= i < names.len() implies kept_as(Map::empty(), #[trigger] names[i])
        == names[i] by {
        assert(item_name(items[i]) == names[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(item_name(items[i]) != item_name(items[j]));
    }
    let made = put_items(Map::empty(), base, names, vs, n);
    let (few, many) = (
        put_items(Map::empty(), none, names, left, n),
        put_items(Map::empty(), none, names, vs, n),
    );
    let whole = put_items(Map::empty(), base, names, left, n);
    lemma_items(base, names, vs, n);
    lemma_items(base, names, left, n);
    lemma_items(none, names, vs, n);
    lemma_items(none, names, left, n);
    lemma_items_in_order(none, names, left, n);
    assert forall|i: int| 0 <= i < n implies {
        let (c, v) = (#[trigger] names[i], vs[i]->Ok_0);
        let is = left[i]->Ok_0;
        is == v || one(is) == v || is == one(v)
    } by {
        let c = names[i];
        assert(as_map(made).contains_key(c));
        if as_map(got).contains_key(c) {
            assert(left[i]->Ok_0 == as_map(got)[c]);
        } else {
            assert(left[i]->Ok_0 == Value::Missing);
        }
    }
    assert forall|c: Text|
        as_map(few).contains_key(c) == as_map(many).contains_key(c) && (#[trigger] as_map(
            few,
        ).contains_key(c) ==> exists|i: int| 0 <= i < n && #[trigger] names[i] == c) by {
        if forall|i: int| 0 <= i < n ==> #[trigger] names[i] != c {
            assert(!as_map(none).contains_key(c));
        } else {
            let i = choose|i: int| 0 <= i < n && #[trigger] names[i] == c;
            assert(as_map(many).contains_key(names[i]));
        }
    }
    assert(same_but_nulls(few, many)) by {
        assert forall|c: Text| #[trigger] as_map(few).contains_key(c) implies as_map(
            many,
        ).contains_key(c) && (as_map(few)[c] == as_map(many)[c] || one(as_map(few)[c]) == as_map(
            many,
        )[c] || as_map(few)[c] == one(as_map(many)[c])) by {
            let i = choose|i: int| 0 <= i < n && #[trigger] names[i] == c;
            assert(as_map(few)[names[i]] == left[i]->Ok_0);
            assert(as_map(many)[names[i]] == vs[i]->Ok_0);
        }
        assert forall|c: Text| #[trigger]
            as_map(many).contains_key(c) && !as_map(few).contains_key(c) implies one(
            as_map(many)[c],
        ) is Missing && !c.contains('.') by {
            assert(as_map(few).contains_key(c));
        }
    }
    assert forall|c: Text|
        {
            &&& as_map(got).contains_key(c) ==> #[trigger] as_map(whole).contains_key(c) && as_map(
                whole,
            )[c] == as_map(got)[c]
            &&& as_map(whole).contains_key(c) && !as_map(got).contains_key(c) ==> as_map(whole)[c]
                == Value::Missing && dotless(c)
        } by {
        if exists|i: int| 0 <= i < n && #[trigger] names[i] == c {
            let i = choose|i: int| 0 <= i < n && #[trigger] names[i] == c;
            assert(as_map(whole)[names[i]] == left[i]->Ok_0);
        } else {
            assert(!is_named(items, c)) by {
                if is_named(items, c) {
                    let k = choose|k: int|
                        0 <= k < items.len() && ((#[trigger] items[k]).gives matches Gives::Named(
                            name,
                            _,
                        ) && name@ == c);
                    assert(item_name(items[k]) == names[k]);
                }
            }
            assert(as_map(made).contains_key(c) == as_map(base).contains_key(c));
            assert(as_map(whole).contains_key(c) == as_map(base).contains_key(c));
        }
    }
}

/// The same of that row: `mv-apply` gives of the items alone what the row beside them is,
/// without what goes.
#[verifier::spinoff_prover]
proof fn lemma_merged_left(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    sub: Tabled,
    row: Record,
    base: Record,
    vs: Seq<Fate<Value>>,
    got: Record,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        !sub.open,
        sub.columns.len() == items.len(),
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] sub.columns[i]).0 == names_of(items)[i],
        all_new(items),
        vs.len() == items.len(),
        plain_names(t, x, adds, items),
        but_for(row, base, |name: Text| touched(t, x, adds, name)),
        forall|name: Text|
            dropped(t, x, adds, items)(name) && !is_listed(t, x, name) && #[trigger] as_map(
                row,
            ).contains_key(name) ==> as_map(row)[name] == Value::Missing,
        ({
            let made = put_items(Map::empty(), base, names_of(items), vs, items.len());
            got == made || same_but_named(items, got, made)
        }),
    ensures
        ({
            let (names, n) = (names_of(items), items.len());
            let few = put_items(Map::empty(), Seq::empty(), names, values_in(got, names), n);
            &&& same_but_nulls(few, put_items(Map::empty(), Seq::empty(), names, vs, n))
            &&& alike(t.stored, merged(t, x, sub, row, few), less(got, dropped(t, x, adds, items)))
        }),
{
    hide(merged);
    hide(but_for);
    let (names, n) = (names_of(items), items.len());
    let left = values_in(got, names);
    assert forall|i: int| 0 <= i < n implies dotless(#[trigger] names[i]) by {
        assert(item_name(items[i]) == names[i]);
        assert(given(items, names[i]));
        assert(doubled(names[i]) == names[i]);
    }
    lemma_values_left(items, base, vs, got);
    lemma_merged_less(t, x, adds, items, sub, row, base, left);
    let gone = dropped(t, x, adds, items);
    let whole = put_items(Map::empty(), base, names, left, n);
    let out = merged(t, x, sub, row, put_items(Map::empty(), Seq::empty(), names, left, n));
    lemma_less_map(whole, gone);
    lemma_less_map(got, gone);
    assert(padded(out, less(got, gone))) by {
        assert forall|key: Text| #[trigger]
            as_map(less(got, gone)).contains_key(key) implies as_map(out).contains_key(key)
            && as_map(out)[key] == as_map(less(got, gone))[key] by {
            assert(as_map(got).contains_key(key));
            assert(as_map(less(whole, gone)).contains_key(key));
        }
        assert forall|key: Text| #[trigger]
            as_map(out).contains_key(key) && !as_map(less(got, gone)).contains_key(
                key,
            ) implies as_map(out)[key] == Value::Missing && dotless(key) by {
            if as_map(less(whole, gone)).contains_key(key) {
                assert(as_map(whole).contains_key(key) && !as_map(got).contains_key(key));
            }
        }
    }
    lemma_alike_padded(t.stored, out, less(got, gone));
}

// ------------------------------------------------------------------ rows in pairs
/// Whether two outcomes of rows are one stop, or rows that are so two by two.
pub(in crate::kql) open spec fn in_pairs(
    a: Fate<Seq<Record>>,
    b: Fate<Seq<Record>>,
    so: spec_fn(Record, Record) -> bool,
) -> bool {
    match b {
        Err(stop) => a == Err::<Seq<Record>, Stop>(stop),
        Ok(bs) => a matches Ok(as_) && as_.len() == bs.len() && forall|i: int|
            0 <= i < bs.len() ==> so(#[trigger] as_[i], bs[i]),
    }
}

proof fn lemma_each_pair(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    so: spec_fn(Record, Record) -> bool,
)
    requires
        forall|i: int| 0 <= i < n ==> in_pairs(#[trigger] f(i), g(i), so),
    ensures
        in_pairs(each_row(n, f), each_row(n, g), so),
    decreases n,
{
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_each_pair(m, f, g, so);
        assert(in_pairs(f(n - 1), g(n - 1), so));
        if let (Ok(a), Ok(b)) = (each_row(m, f), each_row(m, g)) {
            if let (Ok(c), Ok(d)) = (f(n - 1), g(n - 1)) {
                assert forall|i: int| 0 <= i < (b + d).len() implies so(
                    #[trigger] (a + c)[i],
                    (b + d)[i],
                ) by {
                    if i < a.len() {
                        assert(so(a[i], b[i]));
                    } else {
                        assert(so(c[i - a.len()], d[i - a.len()]));
                    }
                }
            }
        }
    }
}

pub(in crate::kql) proof fn lemma_same_start(
    q: Asked,
    t: Tabled,
    a: Seq<Stage>,
    b: Seq<Stage>,
    n: nat,
)
    requires
        n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
    ensures
        after_stages(q, t, a, n) == after_stages(q, t, b, n),
    decreases n,
{
    if 0 < n {
        lemma_same_start(q, t, a, b, (n - 1) as nat);
        assert(a[n - 1] == b[n - 1]);
    }
}

// ------------------------------------------------------------------ the columns
/// Whether some columns are the table's, the lists' types apart, and after them columns that
/// are set and are none of the table's.
spec fn over_table(
    t: Tabled,
    x: Expand,
    set: spec_fn(Text) -> bool,
    columns: Seq<(Text, Type)>,
) -> bool {
    &&& t.columns.len() <= columns.len()
    &&& forall|i: int|
        0 <= i < t.columns.len() ==> (#[trigger] columns[i]).0 == t.columns[i].0 && (!is_listed(
            t,
            x,
            t.columns[i].0,
        ) ==> columns[i] == t.columns[i])
    &&& forall|i: int|
        t.columns.len() <= i < columns.len() ==> set((#[trigger] columns[i]).0) && !has_column(
            t.columns,
            columns[i].0,
        )
}

proof fn lemma_over_set(
    t: Tabled,
    x: Expand,
    set: spec_fn(Text) -> bool,
    columns: Seq<(Text, Type)>,
    name: Text,
    ty: Type,
)
    requires
        over_table(t, x, set, columns),
        set(name),
        has_column(t.columns, name) ==> is_listed(t, x, name),
    ensures
        over_table(t, x, set, set_column(columns, name, ty)),
{
    let after = set_column(columns, name, ty);
    if has_column(columns, name) {
        assert forall|i: int| 0 <= i < t.columns.len() implies (#[trigger] after[i]).0
            == t.columns[i].0 && (!is_listed(t, x, t.columns[i].0) ==> after[i]
            == t.columns[i]) by {
            assert(columns[i].0 == t.columns[i].0);
            if columns[i].0 == name {
                assert(has_column(t.columns, name));
            }
        }
        assert forall|i: int| t.columns.len() <= i < after.len() implies set(
            (#[trigger] after[i]).0,
        ) && !has_column(t.columns, after[i].0) by {
            assert(after[i].0 == columns[i].0);
        }
    } else {
        assert(!has_column(t.columns, name)) by {
            if has_column(t.columns, name) {
                let i = choose|i: int|
                    0 <= i < t.columns.len() && (#[trigger] t.columns[i]).0 == name;
                assert(columns[i].0 == name);
            }
        }
        assert forall|i: int| 0 <= i < t.columns.len() implies (#[trigger] after[i])
            == columns[i] by {}
        assert forall|i: int| t.columns.len() <= i < after.len() implies set(
            (#[trigger] after[i]).0,
        ) && !has_column(t.columns, after[i].0) by {
            if i < columns.len() {
                assert(after[i] == columns[i]);
            }
        }
    }
}

proof fn lemma_over_listed(t: Tabled, x: Expand, set: spec_fn(Text) -> bool, k: nat)
    requires
        k <= x.lists@.len(),
        forall|name: Text| #[trigger] is_listed(t, x, name) ==> set(name),
    ensures
        over_table(t, x, set, listed_columns(t, x, k)),
    decreases k,
{
    if 0 < k {
        lemma_over_listed(t, x, set, (k - 1) as nat);
        if let Some(name) = list_name(t, x.lists@[k - 1].0) {
            assert(is_listed(t, x, name));
            let ty = match x.lists@[k - 1].1 {
                Some(to) => to,
                None => Type::Dyn,
            };
            lemma_over_set(t, x, set, listed_columns(t, x, (k - 1) as nat), name, ty);
        }
    }
}

proof fn lemma_over_sets(
    t: Tabled,
    x: Expand,
    set: spec_fn(Text) -> bool,
    columns: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    n: nat,
)
    requires
        over_table(t, x, set, columns),
        n <= more.len(),
        forall|i: int|
            0 <= i < more.len() ==> set((#[trigger] more[i]).0) && !has_column(
                t.columns,
                more[i].0,
            ),
    ensures
        over_table(t, x, set, set_columns(columns, more, n)),
    decreases n,
{
    if 0 < n {
        lemma_over_sets(t, x, set, columns, more, (n - 1) as nat);
        let m = more[n - 1];
        lemma_over_set(t, x, set, set_columns(columns, more, (n - 1) as nat), m.0, m.1);
    }
}

/// The columns after the stages are so.
proof fn lemma_over_adds(q: Asked, t: Tabled, x: Expand, adds: Seq<Stage>, u: Tabled, n: nat)
    requires
        adds_new(adds),
        adds_apart(t, x, adds),
        over_table(t, x, |name: Text| touched(t, x, adds, name), u.columns),
        n <= adds.len(),
    ensures
        over_table(
            t,
            x,
            |name: Text| touched(t, x, adds, name),
            after_stages(q, u, adds, n).columns,
        ),
    decreases n,
{
    let set = |name: Text| touched(t, x, adds, name);
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_over_adds(q, t, x, adds, u, k);
        let c = after_stages(q, u, adds, k);
        let st = adds[k as int];
        assert(after_stages(q, u, adds, n) == after_stage(q, c, st));
        if let Does::Extend(of) = st.is {
            lemma_names(c.columns, st, of@);
            let names = names_of(of@);
            let typed = columns_typed(names, item_types(q, c, st, of@.len()));
            assert forall|i: int| 0 <= i < typed.len() implies set((#[trigger] typed[i]).0)
                && !has_column(t.columns, typed[i].0) by {
                assert(typed[i].0 == item_name(of@[i]));
                assert(given(of@, typed[i].0));
                assert(added(adds, typed[i].0));
            }
            lemma_over_sets(t, x, set, c.columns, typed, typed.len());
        }
    }
}

/// A name whose columns stay is there after as before.
proof fn lemma_filter_has(
    columns: Seq<(Text, Type)>,
    name: Text,
    keep: spec_fn((Text, Type)) -> bool,
)
    requires
        forall|other: Type| #[trigger] keep((name, other)),
    ensures
        has_column(columns.filter(keep), name) == has_column(columns, name),
    decreases columns.len(),
{
    reveal(Seq::filter);
    if columns.len() > 0 {
        let rest = columns.drop_last();
        let last = columns.last();
        lemma_filter_has(rest, name, keep);
        assert(columns =~= rest.push(last));
        lemma_has_push(rest, last, name);
        if keep(last) {
            lemma_has_push(rest.filter(keep), last, name);
        } else {
            assert(last.0 != name) by {
                if last.0 == name {
                    assert(keep((name, last.1)));
                }
            }
        }
    }
}

proof fn lemma_has_push(columns: Seq<(Text, Type)>, c: (Text, Type), name: Text)
    ensures
        has_column(columns.push(c), name) == (has_column(columns, name) || c.0 == name),
{
    let more = columns.push(c);
    if has_column(columns, name) {
        let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
        assert(more[i].0 == name);
    }
    if c.0 == name {
        assert(more[columns.len() as int].0 == name);
    }
    if has_column(more, name) {
        let i = choose|i: int| 0 <= i < more.len() && (#[trigger] more[i]).0 == name;
        if i < columns.len() {
            assert(columns[i].0 == name);
        }
    }
}

/// Setting a column that stays, and then leaving some out, is leaving them out and setting it.
proof fn lemma_filter_set(
    columns: Seq<(Text, Type)>,
    name: Text,
    ty: Type,
    keep: spec_fn((Text, Type)) -> bool,
)
    requires
        forall|other: Type| #[trigger] keep((name, other)),
    ensures
        set_column(columns, name, ty).filter(keep) == set_column(columns.filter(keep), name, ty),
{
    let after = set_column(columns, name, ty);
    let put = |c: (Text, Type)|
        if c.0 == name {
            (name, ty)
        } else {
            c
        };
    lemma_filter_has(columns, name, keep);
    if has_column(columns, name) {
        assert(after =~= columns.map_values(put));
        assert forall|c: (Text, Type)| keep(#[trigger] put(c)) == keep(c) by {
            if c.0 == name {
                assert(keep((name, ty)));
                assert(keep((name, c.1)));
            }
        }
        lemma_filter_map(columns, put, keep);
        assert(set_column(columns.filter(keep), name, ty) =~= columns.filter(keep).map_values(put));
    } else {
        reveal(Seq::filter);
        assert(after == columns.push((name, ty)));
        assert(after.drop_last() =~= columns);
        assert(keep((name, ty)));
    }
}

proof fn lemma_filter_map(
    of: Seq<(Text, Type)>,
    put: spec_fn((Text, Type)) -> (Text, Type),
    keep: spec_fn((Text, Type)) -> bool,
)
    requires
        forall|c: (Text, Type)| keep(#[trigger] put(c)) == keep(c),
    ensures
        of.map_values(put).filter(keep) == of.filter(keep).map_values(put),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_filter_map(rest, put, keep);
        assert(of.map_values(put).drop_last() =~= rest.map_values(put));
        assert(keep(put(of.last())) == keep(of.last()));
        assert(rest.filter(keep).push(of.last()).map_values(put) =~= rest.filter(keep).map_values(
            put,
        ).push(put(of.last())));
    } else {
        assert(of.map_values(put) =~= Seq::empty());
        assert(Seq::<(Text, Type)>::empty().map_values(put) =~= Seq::empty());
    }
}

proof fn lemma_filter_sets(
    columns: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    n: nat,
    keep: spec_fn((Text, Type)) -> bool,
)
    requires
        n <= more.len(),
        forall|i: int, other: Type|
            0 <= i < more.len() ==> #[trigger] keep(((#[trigger] more[i]).0, other)),
    ensures
        set_columns(columns, more, n).filter(keep) == set_columns(columns.filter(keep), more, n),
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_filter_sets(columns, more, k, keep);
        assert forall|other: Type| #[trigger] keep((more[n - 1].0, other)) by {}
        lemma_filter_set(set_columns(columns, more, k), more[n - 1].0, more[n - 1].1, keep);
    }
}

/// Columns of the same names, whose types differ only where one is set after, come to one.
proof fn lemma_sets_over(
    a: Seq<(Text, Type)>,
    b: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    n: nat,
)
    requires
        n <= more.len(),
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> (#[trigger] a[i]).0 == b[i].0 && (!has_column(more, a[i].0)
                ==> a[i] == b[i]),
    ensures
        set_columns(a, more, n).len() == set_columns(b, more, n).len(),
        forall|i: int|
            0 <= i < set_columns(a, more, n).len() ==> (#[trigger] set_columns(a, more, n)[i]).0
                == set_columns(b, more, n)[i].0 && ((forall|j: int|
                n <= j < more.len() ==> (#[trigger] more[j]).0 != set_columns(a, more, n)[i].0)
                ==> set_columns(a, more, n)[i] == set_columns(b, more, n)[i]),
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_sets_over(a, b, more, k);
        let (c0, d0) = (set_columns(a, more, k), set_columns(b, more, k));
        let name = more[n - 1].0;
        let ty = more[n - 1].1;
        assert(has_column(c0, name) == has_column(d0, name)) by {
            if has_column(c0, name) {
                let i = choose|i: int| 0 <= i < c0.len() && (#[trigger] c0[i]).0 == name;
                assert(d0[i].0 == name);
            }
            if has_column(d0, name) {
                let i = choose|i: int| 0 <= i < d0.len() && (#[trigger] d0[i]).0 == name;
                assert(c0[i].0 == name);
            }
        }
        let (c, d) = (set_column(c0, name, ty), set_column(d0, name, ty));
        assert(set_columns(a, more, n) == c);
        assert(set_columns(b, more, n) == d);
        assert forall|i: int| 0 <= i < c.len() implies (#[trigger] c[i]).0 == d[i].0 && ((forall|
            j: int,
        |
            n <= j < more.len() ==> (#[trigger] more[j]).0 != c[i].0) ==> c[i] == d[i]) by {
            if i < c0.len() {
                assert(c0[i].0 == d0[i].0);
                if c0[i].0 != name && (forall|j: int|
                    n <= j < more.len() ==> (#[trigger] more[j]).0 != c[i].0) {
                    assert forall|j: int| k <= j < more.len() implies (#[trigger] more[j]).0
                        != c0[i].0 by {}
                }
            }
        }
    } else {
        assert forall|i: int|
            0 <= i < a.len() && (forall|j: int|
                0 <= j < more.len() ==> (#[trigger] more[j]).0 != a[i].0) implies #[trigger] a[i]
            == b[i] by {
            assert(!has_column(more, a[i].0));
        }
    }
}

proof fn lemma_filter_none(of: Seq<(Text, Type)>, keep: spec_fn((Text, Type)) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> !keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == Seq::<(Text, Type)>::empty(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !keep(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_filter_none(rest, keep);
        assert(!keep(of[of.len() - 1]));
    }
}

/// Two seqs of columns of the same names, of which the same stay.
proof fn lemma_filter_two(
    a: Seq<(Text, Type)>,
    b: Seq<(Text, Type)>,
    one: spec_fn((Text, Type)) -> bool,
    two: spec_fn((Text, Type)) -> bool,
    more: Seq<(Text, Type)>,
)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> one(#[trigger] a[i]) == two(b[i]) && a[i].0 == b[i].0 && (one(a[i])
                && !has_column(more, a[i].0) ==> a[i] == b[i]),
    ensures
        a.filter(one).len() == b.filter(two).len(),
        forall|i: int|
            0 <= i < a.filter(one).len() ==> (#[trigger] a.filter(one)[i]).0 == b.filter(two)[i].0
                && (!has_column(more, a.filter(one)[i].0) ==> a.filter(one)[i] == b.filter(two)[i]),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies one(#[trigger] x[i]) == two(y[i]) && x[i].0
            == y[i].0 && (one(x[i]) && !has_column(more, x[i].0) ==> x[i] == y[i]) by {
            assert(x[i] == a[i]);
            assert(y[i] == b[i]);
        }
        lemma_filter_two(x, y, one, two, more);
        assert(one(a[a.len() - 1]) == two(b[a.len() - 1]));
    }
}

/// Of columns over the table's: with the items' set and what goes left out, the table's
/// without the lists that the items do not give, and the items' set.
#[verifier::spinoff_prover]
proof fn lemma_same_columns(
    t: Tabled,
    x: Expand,
    set: spec_fn(Text) -> bool,
    columns: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
)
    requires
        over_table(t, x, set, columns),
        forall|name: Text| #[trigger]
            has_column(t.columns, name) ==> set(name) == is_listed(t, x, name),
        forall|name: Text|
            set(name) && #[trigger] has_column(more, name) ==> has_column(t.columns, name),
    ensures
        set_columns(columns, more, more.len()).filter(
            |c: (Text, Type)| !(set(c.0) && !has_column(more, c.0)),
        ) == set_columns(
            t.columns.filter(|c: (Text, Type)| !is_listed(t, x, c.0) || has_column(more, c.0)),
            more,
            more.len(),
        ),
{
    let stays = |c: (Text, Type)| !(set(c.0) && !has_column(more, c.0));
    let mine = |c: (Text, Type)| !is_listed(t, x, c.0) || has_column(more, c.0);
    assert forall|i: int, other: Type| 0 <= i < more.len() implies #[trigger] stays(
        ((#[trigger] more[i]).0, other),
    ) by {
        assert(has_column(more, more[i].0));
    }
    lemma_filter_sets(columns, more, more.len(), stays);
    let head = columns.take(t.columns.len() as int);
    let tail = columns.skip(t.columns.len() as int);
    assert(columns =~= head + tail);
    Seq::filter_distributes_over_add(head, tail, stays);
    assert forall|i: int| 0 <= i < tail.len() implies !stays(#[trigger] tail[i]) by {
        let c = columns[t.columns.len() + i];
        assert(tail[i] == c);
        assert(set(c.0) && !has_column(t.columns, c.0));
        assert(!has_column(more, c.0));
    }
    lemma_filter_none(tail, stays);
    assert(columns.filter(stays) =~= head.filter(stays));
    assert forall|i: int| 0 <= i < t.columns.len() implies stays(#[trigger] head[i]) == mine(
        t.columns[i],
    ) && head[i].0 == t.columns[i].0 && (stays(head[i]) && !has_column(more, head[i].0) ==> head[i]
        == t.columns[i]) by {
        assert(head[i] == columns[i]);
        assert(has_column(t.columns, t.columns[i].0));
    }
    lemma_filter_two(head, t.columns, stays, mine, more);
    let (a, b) = (head.filter(stays), t.columns.filter(mine));
    lemma_sets_over(a, b, more, more.len());
    assert(set_columns(a, more, more.len()) =~= set_columns(b, more, more.len()));
}

proof fn lemma_same_types(q: Asked, a: Tabled, s: Stage, r: Stage, items: Seq<Item>, n: nat)
    requires
        (s.is matches Does::Extend(of) && of@ == items),
        (r.is matches Does::Project(of) && of@ == items),
    ensures
        item_types(q, a, s, n) == item_types(q, a, r, n),
    decreases n,
{
    if 0 < n {
        lemma_same_types(q, a, s, r, items, (n - 1) as nat);
    }
}

// ------------------------------------------------------------------ the theorems
/// Whether the row that `mv-apply` gives back is the other one without what goes.
spec fn left_alike(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    row: Record,
    gone: spec_fn(Text) -> bool,
) -> spec_fn(Record, Record) -> bool {
    |c: Record, d: Record| alike(t.stored, merged(t, x, sub, row, c), less(d, gone))
}

/// Of one row that the stages gave: what the items beside it make of it has what the `project`
/// makes of it, as KQL reads what `mv-apply` gives back.
#[verifier::spinoff_prover]
proof fn lemma_projected_one(
    q: Asked,
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    a: Tabled,
    b: Tabled,
    p: Stage,
    e: Stage,
    row: Record,
    made: Seq<Record>,
    j: int,
    got: Fate<Seq<Record>>,
)
    requires
        p.is matches Does::Project(of) && of@ == items,
        e.is matches Does::Extend(of) && of@ == items,
        all_new(items),
        t.stored == Map::<Text, Text>::empty(),
        a.stored == Map::<Text, Text>::empty(),
        plain_names(t, x, adds, items),
        b == said_of(a, b.may),
        0 <= j < made.len(),
        but_for(row, made[j], |name: Text| touched(t, x, adds, name)),
        forall|name: Text|
            dropped(t, x, adds, items)(name) && !is_listed(t, x, name) && #[trigger] as_map(
                row,
            ).contains_key(name) ==> as_map(row)[name] == Value::Missing,
        stage_at(q, a, e)(made)(j, got),
    ensures
        made_at(q, b, p, made)(j, row_left(got, names_of(items))),
        in_pairs(
            row_left(got, names_of(items)),
            got,
            left_alike(t, x, after_stage(q, b, p), row, dropped(t, x, adds, items)),
        ),
{
    let names = names_of(items);
    let sub = after_stage(q, b, p);
    let gone = dropped(t, x, adds, items);
    lemma_names(a.columns, e, items);
    lemma_names(b.columns, p, items);
    let vs = choose|vs: Seq<Fate<Value>>|
        items_at(q, a, e, made, j, vs) && super::meaning::tables::named::is_made(
            e,
            got,
            #[trigger] item_row(a, e, made[j], vs),
        );
    let entire = item_row(a, e, made[j], vs);
    assert(items_at(q, a, e, made, j, vs) && super::meaning::tables::named::is_made(
        e,
        got,
        entire,
    ));
    assert(items_at(q, b, p, made, j, vs));
    let bare = item_row(b, p, made[j], vs);
    let mine = row_left(got, names);
    if let Ok(out) = got {
        let beside = put_items(Map::empty(), made[j], names, vs, names.len());
        let alone = put_items(Map::empty(), Seq::empty(), names, vs, names.len());
        let few = items_left(out[0], names);
        assert(entire->Ok_0 =~= seq![beside]);
        assert(bare->Ok_0 =~= seq![alone]);
        assert(out =~= seq![out[0]]);
        assert(sub.columns == columns_typed(names, item_types(q, b, p, items.len())));
        lemma_merged_left(t, x, adds, items, sub, row, made[j], vs, out[0]);
        assert(mine->Ok_0 =~= seq![few]);
        assert(left_alike(t, x, sub, row, gone)(few, out[0]));
    }
    assert(super::meaning::tables::named::is_made(p, mine, bare));
}

/// Of the rows that one row expands to: an outcome of the stages and the items beside has one
/// of the stages and the `project`, and what `mv-apply` gives back of that one is the first
/// without what goes, as KQL reads it; a stop is the same stop.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    p: Stage,
    e: Stage,
    rows: Seq<Record>,
    i: int,
    r: Seq<Record>,
    f: Fate<Seq<Record>>,
) -> (h: Fate<Seq<Record>>)
    requires
        projects(q, t, s, x, adds, items, p, e),
        (t.may)(Ok(rows)),
        0 <= i < rows.len(),
        expands(q, t, s, rows[i], Ok(r)),
        run(q, t, x, adds.push(e), adds.len() + 1, r)(f),
    ensures
        run(q, t, x, adds.push(p), adds.len() + 1, r)(h),
        match f {
            Err(stop) => h == f,
            Ok(m) => h matches Ok(o) && alike_rows(
                t.stored,
                given_back(
                    t,
                    x,
                    applied_stages(q, sub_table(t, x, r), s, adds.len() + 1),
                    rows[i],
                    o,
                ),
                without(m, dropped(t, x, adds, items)),
            ),
        },
{
    let of = adds.push(e);
    let stages = adds.push(p);
    let k = adds.len();
    let n = k + 1;
    let row = rows[i];
    let set = |name: Text| touched(t, x, adds, name);
    let gone = dropped(t, x, adds, items);
    let empty = sub_table(t, x, Seq::empty());
    let start = sub_table(t, x, r);
    assert(start == said_of(empty, exactly(Ok(r))));
    assert(of[k as int] == e);
    assert(stages[k as int] == p);
    assert(adds_only(of)) by {
        assert forall|j: int| 0 <= j < of.len() implies is_added(#[trigger] of[j]) by {
            if j < k {
                assert(of[j] == adds[j]);
            }
        }
    }
    lemma_one_step(q, t, s, x, of, exactly(Ok(r)), n, f);
    let g = choose|g: Fate<Seq<Record>>| #[trigger]
        run(q, t, x, of, k, r)(g) && super::applied_rows::step_of(q, t, x, of, k, g, f);
    lemma_expansion_but(q, t, s, x, adds, items, row, r);
    lemma_adds_but(q, t, s, x, adds, items, of, row, r, k, g);
    let a = table_of(q, t, x, of, k);
    let b = after_stages(q, start, of, k);
    lemma_same_shape_after(q, empty, start, of, k);
    assert(b == said_of(a, b.may));
    lemma_same_start(q, start, of, stages, k);
    lemma_names(a.columns, e, items);
    lemma_names(b.columns, p, items);
    let sub = after_stage(q, b, p);
    assert(after_stages(q, start, stages, n) == sub);
    assert(sub.may == then(b.may, made_rows(q, b, p)));
    assert forall|name: Text|
        gone(name) && !is_listed(t, x, name) && #[trigger] as_map(row).contains_key(
            name,
        ) implies as_map(row)[name] == Value::Missing by {
        assert(as_map(rows[i]).contains_key(name));
    }
    assert forall|j: int| 0 <= j < stages.len() implies !((#[trigger] stages[j]).is is Sort) by {
        if j < k {
            assert(stages[j] == adds[j]);
        }
    }
    lemma_applied_stages(q, start, s, n);
    assert(applied_stages(q, start, s, n) == sub);
    match g {
        Err(stop) => {
            assert((b.may)(g));
            g
        },
        Ok(made) => {
            let at = stage_at(q, a, e)(made);
            let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                picks(made.len(), at, pick, f);
            let names = names_of(items);
            let mine = |j: int| row_left(pick(j), names);
            let so = left_alike(t, x, sub, row, gone);
            assert(a.stored == Map::<Text, Text>::empty());
            assert forall|j: int| 0 <= j < made.len() implies made_at(q, b, p, made)(
                j,
                #[trigger] mine(j),
            ) && in_pairs(mine(j), pick(j), so) by {
                assert(at(j, pick(j)));
                assert(but_for(row, made[j], set));
                lemma_projected_one(q, t, x, adds, items, a, b, p, e, row, made, j, pick(j));
            }
            let h = each_row(made.len(), mine);
            assert(picks(made.len(), made_at(q, b, p, made), mine, h));
            assert(made_rows(q, b, p)(made)(h));
            assert((b.may)(g));
            assert((sub.may)(h));
            lemma_each_pair(made.len(), mine, pick, so);
            if let Ok(m) = f {
                let o = h->Ok_0;
                let back = given_back(t, x, sub, row, o);
                let left = without(m, gone);
                assert forall|j: int| 0 <= j < back.len() implies alike(
                    t.stored,
                    #[trigger] back[j],
                    left[j],
                ) by {
                    assert(so(o[j], m[j]));
                }
                assert(alike_rows(t.stored, back, left));
            }
            h
        },
    }
}

/// Of all rows: a stop of the stages and the items beside them is one of `mv-apply`'s, and of
/// rows `mv-apply` gives those without what goes.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_allows(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    p: Stage,
    e: Stage,
    f: Fate<Seq<Record>>,
)
    requires
        projects(q, t, s, x, adds, items, p, e),
        (after_stages(q, expanded(q, t, s), adds.push(e), adds.len() + 1).may)(f),
    ensures
        match f {
            Err(stop) => (applied(q, t, s).may)(f),
            Ok(m) => (applied(q, t, s).may)(Ok(without(m, dropped(t, x, adds, items)))),
        },
{
    let of = adds.push(e);
    let n = adds.len() + 1;
    let gone = dropped(t, x, adds, items);
    let may = expanded(q, t, s).may;
    let want = match f {
        Err(stop) => f,
        Ok(m) => Ok(without(m, gone)),
    };
    lemma_parts(q, t, s, x, of);
    assert(expanded(q, t, s) == said_of(sub_table(t, x, Seq::empty()), may));
    let g = lemma_from(q, t, s, x, of, may, n, f);
    let g0 = choose|g0: Fate<Seq<Record>>| #[trigger]
        (t.may)(g0) && match g0 {
            Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => super::meaning::tables::rows::row_by_row(
                rows.len(),
                expand_at(q, t, s, rows),
            )(g),
        };
    if let Ok(rows) = g0 {
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(rows.len(), expand_at(q, t, s, rows), pick, g);
        assert forall|i: int| 0 <= i < rows.len() implies expands(
            q,
            t,
            s,
            rows[i],
            #[trigger] pick(i),
        ) by {
            assert(expand_at(q, t, s, rows)(i, pick(i)));
        }
        let made = lemma_made(q, t, s, x, of, rows, pick, g, f);
        let so = |c: Record, d: Record| alike(t.stored, c, less(d, gone));
        let back = |i: int|
            choose|b: Fate<Seq<Record>>|
                #![trigger apply_at(q, t, s, rows)(i, b)]
                apply_at(q, t, s, rows)(i, b) && in_pairs(b, made(i), so);
        assert forall|i: int| 0 <= i < rows.len() implies apply_at(q, t, s, rows)(
            i,
            #[trigger] back(i),
        ) && in_pairs(back(i), made(i), so) by {
            assert(expands(q, t, s, rows[i], pick(i)));
            let b = match pick(i) {
                Err(stop) => {
                    let b = Err::<Seq<Record>, Stop>(stop);
                    assert(applies(q, t, s, rows[i], pick(i), b, b));
                    assert(outcomes(pick(i), b));
                    b
                },
                Ok(r) => {
                    let h = lemma_projected_row(q, t, s, x, adds, items, p, e, rows, i, r, made(i));
                    let stages = adds.push(p);
                    assert forall|j: int| 0 <= j < stages.len() implies !((
                    #[trigger] stages[j]).is is Sort) by {
                        if j < adds.len() {
                            assert(stages[j] == adds[j]);
                        }
                    }
                    let start = sub_table(t, x, r);
                    assert(start == said_of(sub_table(t, x, Seq::empty()), exactly(Ok(r))));
                    lemma_applied_stages(q, start, s, n);
                    let sub = applied_stages(q, start, s, n);
                    assert(stages_of(s) == n);
                    assert((sub.may)(h));
                    let b = match h {
                        Err(stop) => h,
                        Ok(o) => Ok(given_back(t, x, sub, rows[i], o)),
                    };
                    assert(applies(q, t, s, rows[i], pick(i), h, b));
                    assert(outcomes(pick(i), h));
                    if let Ok(m) = made(i) {
                        let o = h->Ok_0;
                        let bs = given_back(t, x, sub, rows[i], o);
                        assert forall|j: int| 0 <= j < m.len() implies so(
                            #[trigger] bs[j],
                            m[j],
                        ) by {
                            assert(alike(t.stored, bs[j], without(m, gone)[j]));
                        }
                    }
                    b
                },
            };
            assert(apply_at(q, t, s, rows)(i, b) && in_pairs(b, made(i), so));
        }
        let all = each_row(rows.len(), back);
        lemma_each_pair(rows.len(), back, made, so);
        assert(picks(rows.len(), apply_at(q, t, s, rows), back, all));
        assert((t.may)(g0) && super::meaning::tables::rows::row_by_row(
            rows.len(),
            apply_at(q, t, s, rows),
        )(all));
        assert(then(t.may, apply_rows(q, t, s))(all));
        if let Ok(m) = f {
            let a = all->Ok_0;
            let left = without(m, gone);
            assert forall|j: int| 0 <= j < a.len() implies alike(
                t.stored,
                #[trigger] a[j],
                left[j],
            ) by {
                assert(so(a[j], m[j]));
            }
            assert(alike_rows(t.stored, a, left));
        }
        assert(read_as(t.stored, then(t.may, apply_rows(q, t, s)), all, want));
    } else {
        assert(then(t.may, apply_rows(q, t, s))(f));
        assert(read_as(t.stored, then(t.may, apply_rows(q, t, s)), f, want));
    }
}

// ------------------------------------------------------------------ the two tables' columns
/// Whether a column stays where the names that `gone` says go.
pub(in crate::kql) open spec fn stays_of(gone: spec_fn(Text) -> bool) -> spec_fn(
    (Text, Type),
) -> bool {
    |c: (Text, Type)| !gone(c.0)
}

/// The table of the stages and the items beside them.
pub(in crate::kql) open spec fn beside_of(
    q: Asked,
    t: Tabled,
    s: Stage,
    adds: Seq<Stage>,
    e: Stage,
) -> Tabled {
    after_stages(q, expanded(q, t, s), adds.push(e), adds.len() + 1)
}

/// The columns that the items set beside, typed by the table that the stages make.
spec fn set_by(q: Asked, t: Tabled, s: Stage, adds: Seq<Stage>, items: Seq<Item>, e: Stage) -> Seq<
    (Text, Type),
> {
    columns_typed(
        names_of(items),
        item_types(q, after_stages(q, expanded(q, t, s), adds, adds.len()), e, items.len()),
    )
}

/// The columns of the table that the stages make are the table's and after them what is set,
/// and the items beside set theirs in it.
#[verifier::spinoff_prover]
proof fn lemma_columns_beside(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    p: Stage,
    e: Stage,
)
    requires
        projects(q, t, s, x, adds, items, p, e),
        adds_apart(t, x, adds),
    ensures
        over_table(
            t,
            x,
            |name: Text| touched(t, x, adds, name),
            after_stages(q, expanded(q, t, s), adds, adds.len()).columns,
        ),
        beside_of(q, t, s, adds, e).columns == set_columns(
            after_stages(q, expanded(q, t, s), adds, adds.len()).columns,
            set_by(q, t, s, adds, items, e),
            set_by(q, t, s, adds, items, e).len(),
        ),
{
    let k = adds.len();
    let may = expanded(q, t, s).may;
    let u = expanded(q, t, s);
    lemma_parts(q, t, s, x, adds.push(e));
    assert(u == said_of(sub_table(t, x, Seq::empty()), may));
    let a = after_stages(q, u, adds, k);
    lemma_same_start(q, u, adds.push(e), adds, k);
    assert(adds.push(e)[k as int] == e);
    assert(beside_of(q, t, s, adds, e) == after_stage(q, a, e));
    lemma_names(a.columns, e, items);
    let set = |name: Text| touched(t, x, adds, name);
    lemma_over_listed(t, x, set, x.lists@.len());
    if let Some(index) = x.index {
        assert(set(index@));
        lemma_over_set(t, x, set, listed_columns(t, x, x.lists@.len()), index@, Type::Long);
    }
    assert(over_table(t, x, set, u.columns));
    lemma_over_adds(q, t, x, adds, u, k);
}

/// The columns of `mv-apply` are the table's without the lists that the items do not give, and
/// the items' set in them.
#[verifier::spinoff_prover]
proof fn lemma_columns_applied(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    p: Stage,
    e: Stage,
)
    requires
        projects(q, t, s, x, adds, items, p, e),
    ensures
        applied(q, t, s).columns == set_columns(
            t.columns.filter(
                |c: (Text, Type)|
                    !is_listed(t, x, c.0) || has_column(set_by(q, t, s, adds, items, e), c.0),
            ),
            set_by(q, t, s, adds, items, e),
            set_by(q, t, s, adds, items, e).len(),
        ),
        applied(q, t, s).stored == t.stored,
        applied(q, t, s).given == t.given,
{
    let k = adds.len();
    let n = k + 1;
    let may = expanded(q, t, s).may;
    let u = expanded(q, t, s);
    let stages = adds.push(p);
    lemma_parts(q, t, s, x, adds.push(e));
    let start = sub_table(t, x, Seq::empty());
    assert(u == said_of(start, may));
    assert forall|j: int| 0 <= j < stages.len() implies !((#[trigger] stages[j]).is is Sort) by {
        if j < k {
            assert(stages[j] == adds[j]);
        }
    }
    lemma_applied_stages(q, start, s, n);
    assert(stages_of(s) == n);
    let shape = applied_stages(q, start, s, stages_of(s));
    let b = after_stages(q, start, adds, k);
    lemma_same_start(q, start, stages, adds, k);
    assert(stages[k as int] == p);
    assert(shape == after_stage(q, b, p));
    assert(adds_only(adds)) by {
        assert forall|j: int| 0 <= j < adds.len() implies is_added(#[trigger] adds[j]) by {}
    }
    lemma_same_shape_after(q, start, u, adds, k);
    let a = after_stages(q, u, adds, k);
    lemma_names(b.columns, p, items);
    lemma_types(q, b, a, p, items.len());
    lemma_same_types(q, a, e, p, items, items.len());
    assert(shape.columns =~= set_by(q, t, s, adds, items, e));
}

/// The names of the columns that the items set are theirs.
proof fn lemma_set_names(items: Seq<Item>, more: Seq<(Text, Type)>)
    requires
        more.len() == items.len(),
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] more[i]).0 == item_name(items[i]),
    ensures
        forall|name: Text| #[trigger] has_column(more, name) == given(items, name),
{
    assert forall|name: Text| #[trigger] has_column(more, name) == given(items, name) by {
        if given(items, name) {
            let i = choose|i: int| 0 <= i < items.len() && item_name(#[trigger] items[i]) == name;
            assert(more[i].0 == name);
        }
        if has_column(more, name) {
            let i = choose|i: int| 0 <= i < more.len() && (#[trigger] more[i]).0 == name;
            assert(item_name(items[i]) == name);
        }
    }
}

/// The columns of what is covered are those of the stages and the items beside, without what
/// goes, in their order.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_columns(q: Asked, t: Tabled, s: Stage)
    requires
        covers_applied_projected(q, t, s),
    ensures
        s.is matches Does::Apply(x, stages, _) && (stages@.last().is matches Does::Project(of) && ({
            let adds = adds_of(stages@);
            let e = Stage { is: Does::Extend(of), at: stages@.last().at };
            let gone = dropped(t, x, adds, of@);
            &&& applied(q, t, s).columns == beside_of(q, t, s, adds, e).columns.filter(
                stays_of(gone),
            )
            &&& applied(q, t, s).stored == t.stored
            &&& applied(q, t, s).given == t.given
        })),
{
    hide(covers_pipeline);
    hide(covers_expand);
    hide(covers_computed);
    hide(covers_adds);
    hide(covers_extend);
    lemma_projected_premises(q, t, s);
    if let Does::Apply(x, stages, _) = s.is {
        let p = stages@.last();
        let adds = adds_of(stages@);
        if let Does::Project(of) = p.is {
            let items = of@;
            let e = Stage { is: Does::Extend(of), at: p.at };
            lemma_columns_beside(q, t, s, x, adds, items, p, e);
            lemma_columns_applied(q, t, s, x, adds, items, p, e);
            let a = after_stages(q, expanded(q, t, s), adds, adds.len());
            let more = set_by(q, t, s, adds, items, e);
            lemma_set_names(items, more);
            lemma_filtered(t, x, adds, items, a.columns, more);
        }
    }
}

/// Leaving out what goes of the items set beside is what `mv-apply` does.
#[verifier::spinoff_prover]
proof fn lemma_filtered(
    t: Tabled,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    columns: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
)
    requires
        over_table(t, x, |name: Text| touched(t, x, adds, name), columns),
        adds_apart(t, x, adds),
        given_in_place(t, x, adds, items),
        forall|name: Text| #[trigger] has_column(more, name) == given(items, name),
    ensures
        set_columns(columns, more, more.len()).filter(stays_of(dropped(t, x, adds, items)))
            == set_columns(
            t.columns.filter(|c: (Text, Type)| !is_listed(t, x, c.0) || has_column(more, c.0)),
            more,
            more.len(),
        ),
{
    let set = |name: Text| touched(t, x, adds, name);
    let gone = dropped(t, x, adds, items);
    let stays = stays_of(gone);
    assert forall|name: Text| #[trigger] has_column(t.columns, name) implies set(name) == is_listed(
        t,
        x,
        name,
    ) by {
        assert(!added(adds, name));
    }
    assert forall|name: Text| set(name) && #[trigger] has_column(more, name) implies has_column(
        t.columns,
        name,
    ) by {
        assert(given(items, name));
        assert(touched(t, x, adds, name));
    }
    lemma_same_columns(t, x, set, columns, more);
    let left = |c: (Text, Type)| !(set(c.0) && !has_column(more, c.0));
    assert forall|c: (Text, Type)| #[trigger] stays(c) == left(c) by {
        assert(has_column(more, c.0) == given(items, c.0));
    }
    assert(stays =~= left);
}

// ------------------------------------------------------------------ a check
/// `mv-apply x = l on (where x.a == 1 | project b = x.c)` is covered: its names ask nothing
/// that a table can refuse, as none that it drops is a column of a row's own. What is asked
/// of the expressions and of the list is a premise.
proof fn check_an_apply_that_projects_is_covered(q: Asked, t: Tabled, s: Stage, x: Text, b: Text)
    requires
        s.is matches Does::Apply(of, stages, _) && {
            &&& of.index is None
            &&& of.lists@.len() == 1
            &&& of.lists@[0].0.gives matches Gives::Named(name, Some(_)) && name@ == x
            &&& stages@.len() == 2
            &&& stages@[0].is matches Does::Where(Some(_))
            &&& stages@[1].is matches Does::Project(items) && items@.len() == 1 && (
            items@[0].gives matches Gives::Named(name, Some(e)) && name@ == b && !may_be_column(
                e,
                name@,
            ))
        },
        x != b,
        doubled(x) == x && dotless(x),
        doubled(b) == b && dotless(b),
        t.stored == Map::<Text, Text>::empty(),
        s.is matches Does::Apply(of, stages, _) && (stages@[1].is matches Does::Project(items) && {
            let adds = adds_of(stages@);
            let e = Stage { is: Does::Extend(items), at: stages@[1].at };
            let u = expanded(q, t, s);
            &&& covers_pipeline(q, t, s, of, adds.push(e))
            &&& covers_expand(q, t, of) || covers_computed(q, t, of)
            &&& covers_adds(q, u, adds)
            &&& covers_extend(q, after_stages(q, u, adds, adds.len()), items@)
        }),
        covers_list(q, t, s),
    ensures
        covers_applied(q, t, s),
{
    if let Does::Apply(of, stages, _) = s.is {
        if let Does::Project(items) = stages@[1].is {
            let adds = adds_of(stages@);
            assert(stages@.last() == stages@[1]);
            assert forall|name: Text| !#[trigger] added(adds, name) by {
                assert(adds.len() == 1 && adds[0] == stages@[0]);
            }
            assert forall|name: Text| #[trigger] is_listed(t, of, name) implies name == x by {}
            assert forall|name: Text| #[trigger] given(items@, name) implies name == b by {
                assert(item_name(items@[0]) == b);
            }
            assert(plain_names(t, of, adds, items@));
            assert(holds_no(t, of, dropped(t, of, adds, items@)));
            assert(given_in_place(t, of, adds, items@));
            assert(adds_apart(t, of, adds));
        }
    }
}

} // verus!
