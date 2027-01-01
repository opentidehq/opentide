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
use opentide_semantics::value::{Record, Text, Value, column, with};
use vstd::prelude::*;

use super::applied_plan::{covers_added, covers_adds};
use super::applied_rows::{
    fits, lemma_applied_stages, lemma_from, lemma_made, lemma_one_step, lemma_parts, run, said_of,
    stage_at, table_of,
};
use super::applied_sparse::{dotless, lemma_alike_padded, lemma_put, padded, plain_columns};
use super::applied_where::{
    adds_only, covers_pipeline, is_added, lemma_each_all, lemma_same_shape_after,
};
use super::computed::covers_computed;
use super::extended::{all_new, covers_extend, is_new, item_name};
use super::meaning::tables::expanded::{
    applied, applied_stages, applies, apply_at, apply_rows, expand_at, expanded, expands,
    expansion, given_back, is_listed, list_key, list_name, list_values, listed_row, merged,
    outcomes, rows_expanded, stages_of, sub_table,
};
use super::meaning::tables::named::{
    apart, first_names, gives_many, item_row, items_at, items_of, made_at, made_names, made_rows,
    put_items, refuses_items, untyped,
};
use super::meaning::tables::rows::{alike, alike_rows, exactly, has_column, picks, read_as, then};
use super::meaning::tables::shapes::{columns_typed, item_types};
use super::meaning::{Asked, Tabled, kept_as};
use super::spread::covers_expand;
use super::staged::{after_stage, after_stages};
use super::tree::{Does, Expand, Item, Stage};
use super::types::Type;
use crate::told::applied::{lemma_keys, lemma_less_map, lemma_with_map, less};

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
        touched(t, x, adds, name) || given(items, name) ==> kept_as(Map::empty(), name) == name
            && dotless(name)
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

/// Whether no stage sets a column of the table's name: it would go, and `mv-apply` keeps it.
pub(in crate::kql) open spec fn adds_apart(t: Tabled, adds: Seq<Stage>) -> bool {
    forall|name: Text| #[trigger] added(adds, name) ==> !has_column(t.columns, name)
}

/// Whether the proof covers an `mv-apply` of `where`, `extend` and then one `project`: what it
/// asks of the same with an `extend` of the items, `e`, in the place of the `project`, what
/// `mv-expand` of the lists asks, that the stages are covered, and that what is set can be
/// dropped.
pub(in crate::kql) open spec fn covers_applied_projected(q: Asked, t: Tabled, s: Stage) -> bool {
    s.is matches Does::Apply(x, stages, _) && stages@.len() > 0 && (stages@.last().is matches Does::Project(
        of,
    ) && {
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
        &&& adds_apart(t, adds)
    })
}

/// What is covered meets what the theorem of the rows asks.
pub(in crate::kql) proof fn lemma_projected_premises(q: Asked, t: Tabled, s: Stage)
    requires
        covers_applied_projected(q, t, s),
    ensures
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
proof fn lemma_names(columns: Seq<(Text, Type)>, s: Stage, items: Seq<Item>)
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
        if let Some(index) = x.index {
            assert(set(index@));
            assert(kept_as(Map::empty(), index@) == index@);
            lemma_but_with(row, listed_row(t, x, row, cs, j, n), set, index@, Value::Int(j));
        }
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
    assert(g == item_row(c, st, rows[j], vs));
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
        assert(out =~= seq![made]);
        assert forall|name: Text|
            #![trigger as_map(made).contains_key(name)]
            !set(name) implies as_map(made).contains_key(name) == as_map(row).contains_key(name)
            && (as_map(made).contains_key(name) ==> as_map(made)[name] == as_map(row)[name]) by {
            assert forall|i: int| 0 <= i < names.len() implies #[trigger] names[i] != name by {
                assert(set(names[i]));
            }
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
        alike(
            t.stored,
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
        assert forall|i: int| 0 <= i < sub.columns.len() implies kept_as(
            Map::empty(),
            #[trigger] sub.columns[i].0,
        ) == sub.columns[i].0 && dotless(sub.columns[i].0) by {
            assert(sub.columns[i].0 == names[i]);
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
    lemma_alike_padded(t.stored, out, want);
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

proof fn lemma_same_start(q: Asked, t: Tabled, a: Seq<Stage>, b: Seq<Stage>, n: nat)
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

// ------------------------------------------------------------------ the theorems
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
            let values = |j: int|
                choose|vs: Seq<Fate<Value>>|
                    items_at(q, a, e, made, j, vs) && super::meaning::tables::named::is_made(
                        e,
                        pick(j),
                        #[trigger] item_row(a, e, made[j], vs),
                    );
            let mine = |j: int| item_row(b, p, made[j], values(j));
            let names = names_of(items);
            let so = |c: Record, d: Record|
                alike(t.stored, merged(t, x, sub, row, c), less(d, gone));
            assert forall|j: int| 0 <= j < made.len() implies made_at(q, b, p, made)(
                j,
                #[trigger] mine(j),
            ) && in_pairs(mine(j), pick(j), so) by {
                assert(at(j, pick(j)));
                let vs = values(j);
                assert(items_at(q, a, e, made, j, vs) && pick(j) == item_row(a, e, made[j], vs));
                assert(items_at(q, b, p, made, j, vs));
                assert(mine(j) == item_row(b, p, made[j], vs));
                assert(super::meaning::tables::named::is_made(
                    p,
                    mine(j),
                    item_row(b, p, made[j], vs),
                ));
                if let Ok(out) = pick(j) {
                    let beside = put_items(Map::empty(), made[j], names, vs, names.len());
                    let alone = put_items(Map::empty(), Seq::empty(), names, vs, names.len());
                    assert(out =~= seq![beside]);
                    assert(mine(j)->Ok_0 =~= seq![alone]);
                    assert(sub.columns == columns_typed(names, item_types(q, b, p, items.len())));
                    assert(but_for(row, made[j], set));
                    assert forall|name: Text|
                        gone(name) && !is_listed(t, x, name) && #[trigger] as_map(row).contains_key(
                            name,
                        ) implies as_map(row)[name] == Value::Missing by {
                        assert(as_map(rows[i]).contains_key(name));
                    }
                    lemma_merged_less(t, x, adds, items, sub, row, made[j], vs);
                    assert(so(alone, beside));
                }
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

} // verus!
