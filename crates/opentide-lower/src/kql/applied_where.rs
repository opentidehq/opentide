//! What `mv-apply` makes of a pipeline of `where` alone (#5243): it gives back each row that the
//! pipeline kept, where each row of the table has each of its columns, and the columns are
//! those after the stages. [`check_where_fits`] shows that a plain example, also under a
//! new name, meets what [`fits`] asks.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each, each_row};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, with};
use vstd::prelude::*;

use super::applied_rows::{
    alone, fits, gives_back, has_at, lemma_applied_allows, lemma_applied_stages, lemma_types,
    lively, plain_stages, quiet, quiet_lists, run, said_of, stage_at, table_of,
};
use super::applied_sparse::{dotless, lemma_gives_back, plain_columns};
use super::extended::item_value;
use super::meaning::tables::expanded::{
    applied, applied_columns, applied_stages, cells_at, elements, expanded, expanded_row, expands,
    expansion, given_back, is_listed, is_unnamed, list_key, list_name, list_values, listed_columns,
    listed_row, longest, merged, names_once, put_columns, rows_expanded, stages_of, sub_table,
    well_listed,
};
use super::meaning::tables::named::{items_of, made_names};
use super::meaning::tables::rows::{Rows, alike_rows, exactly, has_column, set_column};
use super::meaning::tables::shapes::{columns_typed, item_types, set_columns};
use super::meaning::tables::{at_row, on_row};
use super::meaning::{Asked, Tabled, found, test, type_of, value};
use super::staged::after_stages;
use super::tree::{Does, Expand, Gives, Says, Stage};
use super::types::Type;
use crate::esql::value::doubled;
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_same_columns,
    lemma_with_in_order, lemma_with_map, less,
};
use crate::told::outcomes::{as_truth, in_order as in_order_values};
use opentide_semantics::env::as_map;

verus! {

/// Whether each of the first `n` stages is a `where` with its condition.
pub(in crate::kql) open spec fn only_where(of: Seq<Stage>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> (#[trigger] of[k]).is matches Does::Where(Some(_))
}

/// Whether each of some rows is one of these, as `P` says.
pub(in crate::kql) open spec fn all_are(rows: Seq<Record>, p: spec_fn(Record) -> bool) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> p(#[trigger] rows[i])
}

/// What all rows of each place are, the rows of all places are.
pub(in crate::kql) proof fn lemma_each_all(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    p: spec_fn(Record) -> bool,
)
    requires
        forall|j: int| 0 <= j < n ==> (#[trigger] f(j) matches Ok(s) ==> all_are(s, p)),
    ensures
        each_row(n, f) matches Ok(all) ==> all_are(all, p),
        (forall|j: int| 0 <= j < n ==> (#[trigger] f(j)) is Ok) ==> each_row(n, f) is Ok,
    decreases n,
{
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_each_all(m, f, p);
        let last = f(n - 1);
        if let (Ok(done), Ok(more)) = (each_row(m, f), last) {
            assert forall|i: int| 0 <= i < (done + more).len() implies p(
                #[trigger] (done + more)[i],
            ) by {
                if i < done.len() {
                    assert(p(done[i]));
                } else {
                    assert(p(more[i - done.len()]));
                }
            }
        }
    }
}

/// `where` keeps rows and their columns: each row it gives is one it was given.
proof fn lemma_where_keeps(
    q: Asked,
    start: Tabled,
    of: Seq<Stage>,
    n: nat,
    f: Fate<Seq<Record>>,
    p: spec_fn(Record) -> bool,
)
    requires
        only_where(of),
        n <= of.len(),
        (after_stages(q, start, of, n).may)(f),
        forall|g: Fate<Seq<Record>>| #[trigger]
            (start.may)(g) ==> (g matches Ok(rows) ==> all_are(rows, p)),
    ensures
        f matches Ok(made) ==> all_are(made, p),
        after_stages(q, start, of, n).columns == start.columns,
        after_stages(q, start, of, n).open == start.open,
        after_stages(q, start, of, n).stored == start.stored,
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        let before = after_stages(q, start, of, k);
        assert(of[n - 1].is matches Does::Where(Some(_)));
        if let Does::Where(Some(e)) = of[n - 1].is {
            let g = choose|g: Fate<Seq<Record>>| #[trigger]
                (before.may)(g) && match g {
                    Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                    Ok(rows) => super::meaning::tables::where_rows(q, before, e)(rows)(f),
                };
            lemma_where_keeps(q, start, of, k, g, p);
            if let (Ok(rows), Ok(made)) = (g, f) {
                let at = super::meaning::tables::where_at(q, before, e, rows);
                let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                    super::meaning::tables::rows::picks(rows.len(), at, pick, f);
                assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] pick(j) matches Ok(s)
                    ==> all_are(s, p)) by {
                    assert(at(j, pick(j)));
                    assert(p(rows[j]));
                }
                lemma_each_all(rows.len(), pick, p);
            }
        }
    }
}

/// Whether an expansion of one list with no number may have made this row of that one.
pub(in crate::kql) open spec fn listed_of(row: Record, name: Text, made: Record) -> bool {
    exists|v: Value| made == #[trigger] with(row, name, v)
}

// ------------------------------------------------------------------ what is covered
/// The `mv-apply` that the meaning's side of a proof covers, of `t`: a pipeline of `where` and
/// `extend` over a closed table whose columns a query can write as they are. Of the stages,
/// that each reads one row alone, never turns the rule off and has an outcome ([`alone`],
/// [`quiet`], [`lively`], and [`quiet_lists`] of the lists) is asked here and not yet
/// derived from what `covers_where` and `covers_extend` promise.
pub(in crate::kql) open spec fn covers_apply(q: Asked, t: Tabled, s: Stage) -> bool {
    s.is matches Does::Apply(x, stages, _) && covers_pipeline(q, t, s, x, stages@)
}

/// The same of stages `of`, which need not be those of `s`: of `s` it reads the lists alone.
pub(in crate::kql) open spec fn covers_pipeline(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
) -> bool {
    &&& well_listed(t, x) && !x.as_arrays && names_once(t.columns, x) && x.index is None
    &&& adds_only(of) && plain_stages(q, t, x, of)
    &&& alone(q, t, x, of) && quiet(q, t, x, of) && lively(q, t, x, of)
    &&& quiet_lists(q, t, s)
    &&& plain_columns(table_of(q, t, x, of, of.len()).columns)
    &&& apart(t.columns) && !t.open && t.stored == Map::<Text, Text>::empty()
}

/// Of a covered `mv-apply`, what `mv-expand` and its stages give is what it allows: each
/// outcome of rows, and the columns.
pub(in crate::kql) proof fn lemma_covered_apply(q: Asked, t: Tabled, s: Stage, f: Fate<Seq<Record>>)
    requires
        covers_apply(q, t, s),
        s.is matches Does::Apply(_, stages, _) && (after_stages(
            q,
            expanded(q, t, s),
            stages@,
            stages@.len(),
        ).may)(f),
    ensures
        (applied(q, t, s).may)(f),
        s.is matches Does::Apply(_, stages, _) && applied(q, t, s).columns == after_stages(
            q,
            expanded(q, t, s),
            stages@,
            stages@.len(),
        ).columns,
{
    lemma_gives_back(q, t, s);
    assert(s.is matches Does::Apply(_, stages, _) && fits(q, t, s, stages@));
    lemma_applied_allows(q, t, s, f);
    lemma_applied_columns(q, t, s);
}

// ------------------------------------------------------------------ the columns
/// Whether no two columns have one name.
pub(in crate::kql) open spec fn apart(columns: Seq<(Text, Type)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < columns.len() ==> (#[trigger] columns[i]).0 != (#[trigger] columns[j]).0
}

/// Whether the columns begin with the names of `base`.
pub(in crate::kql) open spec fn begins(
    base: Seq<(Text, Type)>,
    columns: Seq<(Text, Type)>,
) -> bool {
    &&& base.len() <= columns.len()
    &&& forall|i: int| 0 <= i < base.len() ==> (#[trigger] columns[i]).0 == base[i].0
}

/// A column set leaves the names apart and where they were.
pub(in crate::kql) proof fn lemma_set_grows(
    base: Seq<(Text, Type)>,
    columns: Seq<(Text, Type)>,
    name: Text,
    ty: Type,
)
    requires
        apart(columns),
        begins(base, columns),
    ensures
        apart(set_column(columns, name, ty)),
        begins(base, set_column(columns, name, ty)),
{
    let out = set_column(columns, name, ty);
    if exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name {
        assert forall|i: int| 0 <= i < columns.len() implies (#[trigger] out[i]).0
            == columns[i].0 by {}
    } else {
        assert forall|i: int| 0 <= i < columns.len() implies (#[trigger] out[i]).0
            == columns[i].0 by {}
        assert(out[columns.len() as int].0 == name);
    }
}

proof fn lemma_sets_grow(
    base: Seq<(Text, Type)>,
    columns: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    n: nat,
)
    requires
        apart(columns),
        begins(base, columns),
    ensures
        apart(set_columns(columns, more, n)),
        begins(base, set_columns(columns, more, n)),
    decreases n,
{
    if 0 < n <= more.len() {
        lemma_sets_grow(base, columns, more, (n - 1) as nat);
        lemma_set_grows(
            base,
            set_columns(columns, more, (n - 1) as nat),
            more[n - 1].0,
            more[n - 1].1,
        );
    }
}

proof fn lemma_listed_grow(t: Tabled, x: Expand, k: nat)
    requires
        apart(t.columns),
    ensures
        apart(listed_columns(t, x, k)),
        begins(t.columns, listed_columns(t, x, k)),
    decreases k,
{
    if 0 < k <= x.lists@.len() {
        lemma_listed_grow(t, x, (k - 1) as nat);
        if let Some(name) = list_name(t, x.lists@[k - 1].0) {
            let ty = match x.lists@[k - 1].1 {
                Some(to) => to,
                None => Type::Dyn,
            };
            lemma_set_grows(t.columns, listed_columns(t, x, (k - 1) as nat), name, ty);
        }
    }
}

/// Whether a stage is a `where` with its condition, or an `extend`.
pub(in crate::kql) open spec fn is_added(of: Stage) -> bool {
    match of.is {
        Does::Where(Some(_)) => true,
        Does::Extend(_) => true,
        _ => false,
    }
}

/// Whether each stage is one.
pub(in crate::kql) open spec fn adds_only(of: Seq<Stage>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> is_added(#[trigger] of[k])
}

/// `where` and `extend` leave each column where it was, and an open table open.
proof fn lemma_stages_grow(q: Asked, base: Seq<(Text, Type)>, start: Tabled, of: Seq<Stage>, n: nat)
    requires
        adds_only(of),
        n <= of.len(),
        apart(start.columns),
        begins(base, start.columns),
    ensures
        apart(after_stages(q, start, of, n).columns),
        begins(base, after_stages(q, start, of, n).columns),
        after_stages(q, start, of, n).stored == start.stored,
        start.open ==> after_stages(q, start, of, n).open,
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_stages_grow(q, base, start, of, k);
        let before = after_stages(q, start, of, k);
        let st = of[n - 1];
        assert(is_added(of[n - 1]));
        if let Does::Extend(_) = st.is {
            let made = columns_typed(
                made_names(before.columns, st),
                item_types(q, before, st, items_of(st).len()),
            );
            lemma_sets_grow(base, before.columns, made, made.len());
        }
    }
}

/// Columns set on those they begin with are themselves.
proof fn lemma_sets_all(base: Seq<(Text, Type)>, more: Seq<(Text, Type)>, n: nat)
    requires
        apart(more),
        begins(base, more),
        n <= more.len(),
    ensures
        set_columns(base, more, n) == if n <= base.len() {
            more.take(n as int) + base.skip(n as int)
        } else {
            more.take(n as int)
        },
    decreases n,
{
    if n == 0 {
        assert(more.take(0) + base.skip(0) =~= base);
    } else {
        let m = (n - 1) as nat;
        lemma_sets_all(base, more, m);
        let had = set_columns(base, more, m);
        let (name, ty) = more[n - 1];
        if n <= base.len() {
            assert(had[n - 1].0 == name) by {
                assert(had[n - 1] == base[n - 1]);
                assert(more[n - 1].0 == base[n - 1].0);
            }
            assert forall|i: int| 0 <= i < had.len() && i != n - 1 implies (#[trigger] had[i]).0
                != name by {
                if i < m {
                    assert(had[i] == more[i]);
                } else {
                    assert(had[i] == base[i]);
                    assert(more[i].0 == base[i].0);
                }
            }
            assert(set_column(had, name, ty) =~= more.take(n as int) + base.skip(n as int));
        } else {
            assert(had =~= more.take(m as int));
            assert forall|i: int| 0 <= i < had.len() implies (#[trigger] had[i]).0 != name by {
                assert(had[i] == more[i]);
            }
            assert(set_column(had, name, ty) =~= more.take(n as int));
        }
    }
}

/// The columns of an `mv-apply` of `where` and `extend` are those of `mv-expand` and the same
/// stages, and so are whether it is open and how its columns are stored.
pub(in crate::kql) proof fn lemma_applied_columns(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Apply(x, stages, _) && well_listed(t, x) && adds_only(stages@)
            && names_once(t.columns, x) && x.index is None,
        apart(t.columns),
    ensures
        s.is matches Does::Apply(_, stages, _) && ({
            let after = after_stages(q, expanded(q, t, s), stages@, stages@.len());
            let made = applied(q, t, s);
            &&& made.columns == after.columns
            &&& made.open == after.open
            &&& made.stored == after.stored
            &&& made.given == t.given
        }),
{
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        let n = of.len();
        let start = sub_table(t, x, Seq::empty());
        let from = expanded(q, t, s);
        lemma_listed_grow(t, x, x.lists@.len());
        assert forall|k: int| 0 <= k < n implies !((#[trigger] of[k]).is is Sort) by {
            assert(is_added(of[k]));
        }
        lemma_applied_stages(q, start, s, n);
        lemma_stages_grow(q, t.columns, start, of, n);
        lemma_same_shape_after(q, start, from, of, n);
        let shape = after_stages(q, start, of, n);
        assert(stages_of(s) == n);
        let keep = |c: (Text, Type)| !is_listed(t, x, c.0) || has_column(shape.columns, c.0);
        assert forall|i: int| 0 <= i < t.columns.len() implies keep(#[trigger] t.columns[i]) by {
            assert(shape.columns[i].0 == t.columns[i].0);
        }
        lemma_keeps_all(t.columns, keep);
        lemma_sets_all(t.columns, shape.columns, shape.columns.len());
        assert(applied_columns(t, x, shape) =~= shape.columns);
    }
}

/// Stages that only add leave the names that a query bound before them as they were.
pub(in crate::kql) proof fn lemma_given_stays(q: Asked, t: Tabled, of: Seq<Stage>, n: nat)
    requires
        adds_only(of),
        n <= of.len(),
    ensures
        after_stages(q, t, of, n).given == t.given,
    decreases n,
{
    if 0 < n {
        lemma_given_stays(q, t, of, (n - 1) as nat);
        assert(is_added(of[n - 1]));
    }
}

proof fn lemma_keeps_all(of: Seq<(Text, Type)>, keep: spec_fn((Text, Type)) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies keep(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_keeps_all(rest, keep);
        assert(keep(of[of.len() - 1]));
        assert(rest.push(of.last()) =~= of);
    }
}

/// The columns after `where` and `extend` do not depend on the rows before them.
pub(in crate::kql) proof fn lemma_same_shape_after(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    n: nat,
)
    requires
        adds_only(of),
        n <= of.len(),
        b == said_of(a, b.may),
    ensures
        after_stages(q, b, of, n) == said_of(
            after_stages(q, a, of, n),
            after_stages(q, b, of, n).may,
        ),
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_same_shape_after(q, a, b, of, k);
        let st = of[n - 1];
        assert(is_added(of[n - 1]));
        if let Does::Extend(_) = st.is {
            lemma_types(
                q,
                after_stages(q, a, of, k),
                after_stages(q, b, of, k),
                st,
                items_of(st).len(),
            );
        }
    }
}

// ------------------------------------------------------------------ a plain example
/// `mv-apply l on (where b)`, `l` a column of lists and `b` a `bool` beside it.
pub(in crate::kql) open spec fn is_plain_where(t: Tabled, s: Stage, b: Text, l: Text) -> bool {
    s.is matches Does::Apply(x, stages, _) && {
        &&& !x.as_arrays && x.index is None && x.limit is None
        &&& x.lists@.len() == 1 && x.lists@[0].1 is None
        &&& x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n) && n.text@
            == l
        &&& stages@.len() == 1
        &&& stages@[0].is matches Does::Where(Some(w)) && w.says matches Says::Name(m) && m.text@
            == b
        &&& b != l && doubled(b) == b && doubled(l) == l
        &&& dotless(b) && dotless(l)
        &&& t.columns == seq![(b, Type::Bool), (l, Type::Dyn)]
        &&& t.stored == Map::<Text, Text>::empty() && !t.open
    }
}

/// `mv-apply` of one value of a row as `new`, on `(where b)`, over the same two columns: `new` is
/// the name of the lists, or a third one.
pub(in crate::kql) open spec fn is_where_beside(
    t: Tabled,
    s: Stage,
    b: Text,
    l: Text,
    new: Text,
) -> bool {
    s.is matches Does::Apply(x, stages, _) && {
        &&& !x.as_arrays && x.index is None && x.limit is None
        &&& x.lists@.len() == 1 && x.lists@[0].1 is None
        &&& x.lists@[0].0.gives is Unnamed || (x.lists@[0].0.gives matches Gives::Named(_, Some(_)))
        &&& list_name(t, x.lists@[0].0) == Some(new) && !is_unnamed(t.columns, x.lists@[0].0)
        &&& stages@.len() == 1
        &&& stages@[0].is matches Does::Where(Some(w)) && w.says matches Says::Name(m) && m.text@
            == b
        &&& b != l && doubled(b) == b && b != new
        &&& doubled(l) == l && doubled(new) == new
        &&& dotless(b) && dotless(l) && dotless(new)
        &&& t.columns == seq![(b, Type::Bool), (l, Type::Dyn)]
        &&& t.stored == Map::<Text, Text>::empty() && !t.open
    }
}

/// Whether the value of its list turns the rule off at no row.
pub(in crate::kql) open spec fn stays_on(q: Asked, t: Tabled, s: Stage) -> bool {
    s.is matches Does::Apply(x, _, _) && forall|row: Record, f: Fate<Value>| #[trigger]
        value(on_row(q, t, row), item_value(x.lists@[0].0))(f) ==> f != Err::<Value, Stop>(
            Stop::Off,
        )
}

/// The columns over the elements: those of the table, and `new` where it is a third name.
pub(in crate::kql) proof fn lemma_beside_columns(t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        ({
            let listed = set_column(t.columns, new, Type::Dyn);
            &&& listed == if new == l {
                t.columns
            } else {
                t.columns.push((new, Type::Dyn))
            }
            &&& found(listed, b) == Some(Type::Bool)
            &&& apart(t.columns)
            &&& plain_columns(listed)
            &&& s.is matches Does::Apply(x, _, _) && listed_columns(t, x, x.lists@.len()) == listed
        }),
{
    let listed = set_column(t.columns, new, Type::Dyn);
    assert(t.columns[0].0 == b && t.columns[1].0 == l);
    if new == l {
        assert(listed =~= t.columns);
    } else {
        assert forall|i: int| 0 <= i < t.columns.len() implies (#[trigger] t.columns[i]).0
            != new by {}
        assert(listed =~= t.columns.push((new, Type::Dyn)));
    }
    reveal_with_fuel(found, 4);
    if let Does::Apply(x, _, _) = s.is {
        reveal_with_fuel(listed_columns, 2);
    }
}

/// The plain example is one, and its value, a column by its name, stops nothing.
proof fn lemma_plain_is_beside(q: Asked, t: Tabled, s: Stage, b: Text, l: Text)
    requires
        is_plain_where(t, s, b, l),
    ensures
        is_where_beside(t, s, b, l, l),
        stays_on(q, t, s),
{
    if let Does::Apply(x, _, _) = s.is {
        reveal_with_fuel(found, 3);
        assert(list_name(t, x.lists@[0].0) == Some(l));
        if let Gives::Unnamed(e) = x.lists@[0].0.gives {
            assert forall|row: Record, f: Fate<Value>| #[trigger]
                value(on_row(q, t, row), e)(f) implies f != Err::<Value, Stop>(Stop::Off) by {
                assert(found(on_row(q, t, row).columns, l) == Some(Type::Dyn));
            }
        }
    }
}

/// What the `where` of the example keeps of a row.
spec fn keeps(b: Text, row: Record) -> Fate<Seq<Record>> {
    match as_truth(Ok::<Value, Stop>(one(column(Value::Map(row), b)))) {
        Ok(Truth::True) => Ok(seq![row]),
        _ => Ok(Seq::empty()),
    }
}

/// Its condition says one thing of each row, by the row alone.
proof fn lemma_plain_test(
    q: Asked,
    t: Tabled,
    at: Tabled,
    s: Stage,
    b: Text,
    l: Text,
    new: Text,
    a: Seq<Record>,
    i: int,
    g: Fate<Seq<Record>>,
)
    requires
        is_where_beside(t, s, b, l, new),
        at.columns == set_column(t.columns, new, Type::Dyn),
        at.stored == t.stored,
        0 <= i < a.len(),
    ensures
        s.is matches Does::Apply(_, stages, _) && stage_at(q, at, stages@[0])(a)(i, g) == (g
            == keeps(b, a[i])),
{
    if let Does::Apply(_, stages, _) = s.is {
        if let Does::Where(Some(e)) = stages@[0].is {
            let here = at_row(q, at, a, i);
            lemma_beside_columns(t, s, b, l, new);
            assert(found(here.columns, b) == Some(Type::Bool));
            let said = Ok::<Value, Stop>(one(column(Value::Map(a[i]), b)));
            assert forall|f: Fate<Value>| #[trigger] value(here, e)(f) == (f == said) by {}
            assert(type_of(here, e) == Type::Bool);
            assert forall|v: Fate<Truth>| #[trigger] test(here, e)(v) == (v == as_truth(said)) by {
                assert(value(here, e)(said));
            }
            let may = test(here, e);
            assert(may(as_truth(said)));
        }
    }
}

/// No row's expansion turns the rule off, where the value of the list does not.
proof fn lemma_beside_lists(q: Asked, t: Tabled, s: Stage, row: Record, g: Fate<Seq<Record>>)
    requires
        s.is matches Does::Apply(x, _, _) && x.limit is None && x.index is None && names_once(
            t.columns,
            x,
        ) && x.lists@.len() == 1 && x.lists@[0].1 is None && (x.lists@[0].0.gives is Unnamed || (
        x.lists@[0].0.gives matches Gives::Named(_, Some(_)))),
        stays_on(q, t, s),
        expands(q, t, s, row, g),
    ensures
        g != Err::<Seq<Record>, Stop>(Stop::Off),
{
    if let Does::Apply(x, ..) = s.is {
        let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
            list_values(q, t, s, row, vs) && #[trigger] expansion(q, t, x, row, vs, cs, g);
        assert(value(on_row(q, t, row), item_value(x.lists@[0].0))(vs[0]));
        if vs[0] is Ok {
            let lists = Seq::new(1, |k: int| elements(vs[k]->Ok_0, x.as_arrays));
            let many = longest(lists, None);
            let f = rows_expanded(t, x, row, cs, 1);
            assert forall|j: int| 0 <= j < many implies (#[trigger] f(j)) is Ok && (f(j) matches Ok(
                r,
            ) ==> all_are(r, |m: Record| true)) by {
                assert(cs[0][j] is Ok);
                let cells = cells_at(cs, j, 1);
                assert(cells[0] == cs[0][j]);
                reveal_with_fuel(each, 2);
                assert(in_order_values(cells) is Ok);
            }
            lemma_each_all(many, f, |m: Record| true);
            assert(g == each_row(many, f));
        }
    }
}

/// The tables of its stages have the columns of the list's, whatever their rows.
#[verifier::spinoff_prover]
proof fn lemma_where_tables(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        s.is matches Does::Apply(x, stages, _) && stages@.len() == 1 && {
            let here = table_of(q, t, x, stages@, 0);
            here.columns == set_column(t.columns, new, Type::Dyn) && here.stored == t.stored
        },
{
    if let Does::Apply(x, stages, _) = s.is {
        let listed = set_column(t.columns, new, Type::Dyn);
        lemma_beside_columns(t, s, b, l, new);
        assert(well_listed(t, x));
        assert(names_once(t.columns, x)) by {
            reveal(names_once);
        }
        assert forall|rows: Seq<Record>| #![auto] sub_table(t, x, rows).columns == listed by {}
        assert(table_of(q, t, x, stages@, 0) == sub_table(t, x, Seq::empty()));
    }
}

/// Its condition does not ask which rows there are.
#[verifier::spinoff_prover]
proof fn lemma_where_alone(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        s.is matches Does::Apply(x, stages, _) && alone(q, t, x, stages@),
{
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        lemma_where_tables(q, t, s, b, l, new);
        reveal(alone);
        assert forall|
            k: int,
            m1: Rows,
            m2: Rows,
            a: Seq<Record>,
            i: int,
            c: Seq<Record>,
            j: int,
            g: Fate<Seq<Record>>,
        |
            0 <= k < of.len() && 0 <= i < a.len() && 0 <= j < c.len() && a[i] == c[j] implies (
        #[trigger] stage_at(q, said_of(table_of(q, t, x, of, k as nat), m1), of[k])(a)(i, g)) == (
        #[trigger] stage_at(q, said_of(table_of(q, t, x, of, k as nat), m2), of[k])(c)(j, g)) by {
            let here = table_of(q, t, x, of, 0);
            lemma_plain_test(q, t, said_of(here, m1), s, b, l, new, a, i, g);
            lemma_plain_test(q, t, said_of(here, m2), s, b, l, new, c, j, g);
        }
    }
}

/// Its condition never turns the rule off.
#[verifier::spinoff_prover]
proof fn lemma_where_quiet(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        s.is matches Does::Apply(x, stages, _) && quiet(q, t, x, stages@),
{
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        lemma_where_tables(q, t, s, b, l, new);
        reveal(quiet);
        assert forall|k: int, a: Seq<Record>, i: int, g: Fate<Seq<Record>>|
            0 <= k < of.len() && 0 <= i < a.len() && #[trigger] stage_at(
                q,
                table_of(q, t, x, of, k as nat),
                of[k],
            )(a)(i, g) implies g != Err::<Seq<Record>, Stop>(Stop::Off) by {
            lemma_plain_test(q, t, table_of(q, t, x, of, 0), s, b, l, new, a, i, g);
        }
    }
}

/// Its condition says something of each row.
#[verifier::spinoff_prover]
proof fn lemma_where_lively(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        s.is matches Does::Apply(x, stages, _) && lively(q, t, x, stages@),
{
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        lemma_where_tables(q, t, s, b, l, new);
        reveal(lively);
        assert forall|k: int, a: Seq<Record>, i: int|
            0 <= k < of.len() && 0 <= i < a.len() implies #[trigger] has_at(
            stage_at(q, table_of(q, t, x, of, k as nat), of[k])(a),
            i,
        ) by {
            let g = keeps(b, a[i]);
            lemma_plain_test(q, t, table_of(q, t, x, of, 0), s, b, l, new, a, i, g);
            assert(stage_at(q, table_of(q, t, x, of, k as nat), of[k])(a)(i, g));
        }
    }
}

/// What the quiet lists of such a stage ask of it.
#[verifier::spinoff_prover]
proof fn check_where_one_list(t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        s.is matches Does::Apply(x, _, _) && x.limit is None && x.index is None && names_once(
            t.columns,
            x,
        ) && x.lists@.len() == 1 && x.lists@[0].1 is None && (x.lists@[0].0.gives is Unnamed || (
        x.lists@[0].0.gives matches Gives::Named(_, Some(_)))),
{
    reveal(names_once);
}

/// Nothing in the lists of such a stage is said to be off.
#[verifier::spinoff_prover]
proof fn check_where_quiet_lists(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
        stays_on(q, t, s),
    ensures
        quiet_lists(q, t, s),
{
    hide(expands);
    hide(is_where_beside);
    hide(stays_on);
    check_where_one_list(t, s, b, l, new);
    reveal(quiet_lists);
    assert forall|row: Record, g: Fate<Seq<Record>>| #[trigger] expands(q, t, s, row, g) implies g
        != Err::<Seq<Record>, Stop>(Stop::Off) by {
        lemma_beside_lists(q, t, s, row, g);
    }
}

/// Its `where` leaves the columns of the expansion.
#[verifier::spinoff_prover]
proof fn check_where_columns(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
    ensures
        s.is matches Does::Apply(x, stages, _) && plain_columns(
            table_of(q, t, x, stages@, 1).columns,
        ),
{
    lemma_beside_columns(t, s, b, l, new);
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        let listed = set_column(t.columns, new, Type::Dyn);
        assert(names_once(t.columns, x)) by {
            reveal(names_once);
        }
        assert(table_of(q, t, x, of, 0) == sub_table(t, x, Seq::empty()));
        assert(of[0].is matches Does::Where(Some(_)));
        assert(table_of(q, t, x, of, 1).columns == listed);
    }
}

/// Such a stage meets what `fits` asks, whatever columns its rows lack: what the
/// theorem says is said of something.
#[verifier::spinoff_prover]
proof fn check_where_fits(q: Asked, t: Tabled, s: Stage, b: Text, l: Text, new: Text)
    requires
        is_where_beside(t, s, b, l, new),
        stays_on(q, t, s),
    ensures
        s.is matches Does::Apply(x, stages, _) && fits(q, t, s, stages@) && gives_back(
            q,
            t,
            s,
            x,
            stages@,
        ),
{
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        let listed = set_column(t.columns, new, Type::Dyn);
        lemma_beside_columns(t, s, b, l, new);
        assert(well_listed(t, x));
        assert(names_once(t.columns, x)) by {
            reveal(names_once);
        }
        assert forall|rows: Seq<Record>| #![auto] sub_table(t, x, rows).columns == listed by {}
        assert(table_of(q, t, x, of, 0) == sub_table(t, x, Seq::empty()));
        assert(plain_stages(q, t, x, of)) by {
            reveal(plain_stages);
        }
        lemma_where_alone(q, t, s, b, l, new);
        lemma_where_quiet(q, t, s, b, l, new);
        lemma_where_lively(q, t, s, b, l, new);
        check_where_quiet_lists(q, t, s, b, l, new);
        assert(adds_only(of)) by {
            assert forall|k: int| 0 <= k < of.len() implies is_added(#[trigger] of[k]) by {}
        }
        check_where_columns(q, t, s, b, l, new);
        lemma_gives_back(q, t, s);
    }
}

/// Such a stage is covered.
pub(in crate::kql) proof fn check_where_beside_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    b: Text,
    l: Text,
    new: Text,
)
    requires
        is_where_beside(t, s, b, l, new),
        stays_on(q, t, s),
    ensures
        covers_apply(q, t, s),
{
    check_where_fits(q, t, s, b, l, new);
    lemma_beside_columns(t, s, b, l, new);
    if let Does::Apply(x, stages, _) = s.is {
        assert(adds_only(stages@)) by {
            assert forall|k: int| 0 <= k < stages@.len() implies is_added(
                #[trigger] stages@[k],
            ) by {}
        }
        assert(table_of(q, t, x, stages@, 1).columns == set_column(t.columns, new, Type::Dyn)) by {
            reveal_with_fuel(after_stages, 2);
            assert(stages@[0].is matches Does::Where(Some(_)));
        }
    }
}

/// The plain example is covered.
pub(in crate::kql) proof fn check_where_covered(q: Asked, t: Tabled, s: Stage, b: Text, l: Text)
    requires
        is_plain_where(t, s, b, l),
    ensures
        covers_apply(q, t, s),
{
    lemma_plain_is_beside(q, t, s, b, l);
    check_where_beside_covered(q, t, s, b, l, l);
}

} // verus!
