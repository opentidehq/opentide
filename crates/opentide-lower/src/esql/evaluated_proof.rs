//! What `EVAL` needs of the frame: a plan that gives still gives where the session has
//! more plans, where it is named, and where a `map` of one column is put over it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Crumb, Fate, Scope, Stop, Table, Tuple, each, each_row};
use opentide_semantics::equation::map_is;
use opentide_semantics::json as formal;
use opentide_semantics::json::Json;
use opentide_semantics::keys::{Reads, read_all};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{Record, Text, Value, over, with};
use vstd::prelude::*;

use super::expr::Lower;
use super::expr::Stands;
use super::fits::{
    cols_of, covered, extends, fits, gives_expr, lemma_extends_trans, proved, singles_hold, steady,
    typed, written_only,
};
use super::meaning::{Columns, type_of, value};
use super::staged::{How, gives, is_read, singles};
use super::stages::Flow;
use super::stages::{Told, all_titled, asked, title};
use super::value::Val;
use super::value::doubled;
use crate::esql::staged::then;
use crate::form::Value as _;
use crate::made::nodes::{is_node, lemma_map_says, lemma_ref_says};
use crate::made::{dressed, lemma_absent, lemma_dressed_plan, lemma_there, says_plan, says_term};
use crate::made::{each_pair, pair};
use crate::session::refers;
use crate::told::rows::lemma_ref_tells;
use crate::told::worth;
use crate::told::{gives as term_gives, lemma_each};
use opentide_esql::reading::{Expr, Field};

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// A plan that gives still gives where the session has more plans in front of those it
/// had.
pub(super) proof fn lemma_gives_more(
    j: Json,
    h: How,
    more: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        gives(j, h, cols, series, may),
    ensures
        gives(j, more, cols, series, may),
{
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(more, w) implies #[trigger] super::staged::gives_so(
        p,
        more,
        w,
        at,
        cols,
        series,
        may,
    ) by {
        assert forall|i: int| 0 <= i < h.named.len() implies w.module.plans.contains_key(
            (#[trigger] h.named[i]).0,
        ) && says_plan(h.named[i].1, w.module.plans[h.named[i].0]) by {
            assert(more.named[i] == h.named[i]);
        }
        assert(is_read(h, w));
        assert(super::staged::gives_so(p, h, w, at, cols, series, may));
    }
}

/// A written reference to a plan is read as one.
pub(super) proof fn lemma_reads_ref(r: Json, name: Text, p: means::Plan)
    requires
        refers(r, name),
        says_plan(r, p),
    ensures
        p == (means::Plan::Ref { plan: name }),
{
    letters!["node" "ref" "plan"];
    let all = seq![("node"@, Json::Str("ref"@))] + seq![("plan"@, Json::Str(name))];
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(get(r, "node"@) == member(all, "node"@));
    assert(get(r, "plan"@) == member(all, "plan"@));
    lemma_ref_says(r, p);
}

/// A plan with a name gives, where it is named, what it gives.
pub(super) proof fn lemma_gives_named(
    j: Json,
    r: Json,
    name: Text,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        refers(r, name),
        gives(j, h, cols, series, may),
    ensures
        gives(r, How { t: h.t, named: h.named.push((name, j)) }, cols, series, may),
{
    reveal(gives);
    let named = h.named.push((name, j));
    let more = How { t: h.t, named };
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(more, w) implies #[trigger] super::staged::gives_so(
        p,
        more,
        w,
        at,
        cols,
        series,
        may,
    ) by {
        lemma_reads_ref(r, name, p);
        let last = h.named.len() as int;
        assert(named[last] == (name, j));
        assert(w.module.plans.contains_key(name) && says_plan(j, w.module.plans[name]));
        lemma_ref_tells(w, p, at);
        let below = Scope { site: at.site.at(Crumb::Plan(name)), ..at };
        assert forall|i: int| 0 <= i < h.named.len() implies w.deeper().module.plans.contains_key(
            (#[trigger] h.named[i]).0,
        ) && says_plan(h.named[i].1, w.deeper().module.plans[h.named[i].0]) by {
            assert(named[i] == h.named[i]);
        }
        assert(is_read(h, w.deeper()));
        assert(super::staged::gives_so(
            w.module.plans[name],
            h,
            w.deeper(),
            below,
            cols,
            series,
            may,
        ));
    }
}

/// What stands beside a node, as its place, changes nothing.
pub(super) proof fn lemma_gives_dressed(
    r: Json,
    node: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        dressed(r, node),
        gives(node, h, cols, series, may),
    ensures
        gives(r, h, cols, series, may),
{
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(h, w) implies #[trigger] super::staged::gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        may,
    ) by {
        lemma_dressed_plan(r, node, p);
        assert(super::staged::gives_so(p, h, w, at, cols, series, may));
    }
}

/// What a `map` that only sets one column is read as.
pub(super) proof fn lemma_map_names(input: Json, set: Json, j: Json, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(j, "map"@, seq![("input"@, input), ("set"@, set)]),
    ensures
        p matches means::Plan::Map { input: q, set: made, keep, drop } && says_plan(input, *q) && (
        set matches Json::List(all) && all.len() == made.len() && forall|i: int|
            0 <= i < all.len() ==> (#[trigger] all[i] matches Json::List(two) && two.len() == 2
                && two[0] == Json::Str(made[i].0) && says_term(two[1], made[i].1))) && keep is None
            && drop.names.len() == 0 && drop.like.len() == 0,
{
    letters!["node" "input" "set" "keep" "keep_like" "drop" "drop_like" "map"];
    assert("node"@ != "keep"@ && "node"@ != "drop"@) by {
        assert("node"@[0] != "keep"@[0]);
        assert("node"@[0] != "drop"@[0]);
    }
    let all = seq![("node"@, Json::Str("map"@)), ("input"@, input), ("set"@, set)];
    assert(seq![("node"@, Json::Str("map"@))] + seq![("input"@, input), ("set"@, set)] =~= all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "set"@) == member(all, "set"@));
    assert(get(j, "keep"@) == member(all, "keep"@));
    assert(get(j, "keep_like"@) == member(all, "keep_like"@));
    assert(get(j, "drop"@) == member(all, "drop"@));
    assert(get(j, "drop_like"@) == member(all, "drop_like"@));
    lemma_map_says(j, p);
}

/// What stays of a row, where nothing is kept to and nothing dropped, is the row.
pub(super) proof fn lemma_stays(row: Record, keep: Option<means::Naming>, drop: means::Naming)
    requires
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(row, keep, drop) == row,
{
    let f = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert forall|c: (Text, Value)| #[trigger] f(c) by {
        assert(!drop.names.contains(c.0));
    }
    lemma_filter_true(row, f);
}

/// A filter that every element meets keeps all of them.
proof fn lemma_filter_true(row: Record, f: spec_fn((Text, Value)) -> bool)
    requires
        forall|c: (Text, Value)| #[trigger] f(c),
    ensures
        row.filter(f) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_filter_true(row.drop_last(), f);
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// A row with one column set over it is that column written.
pub(super) proof fn lemma_over_one(row: Record, name: Text, v: Value)
    ensures
        over(row, seq![(name, v)]) == with(row, name, v),
{
    assert(seq![(name, v)].drop_last() =~= Seq::<(Text, Value)>::empty());
    assert(over(row, Seq::empty()) == row);
}

/// Where each number below `n` gives one row, the rows are those, in order.
proof fn lemma_each_one<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, of: Seq<T>)
    requires
        n <= of.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(seq![of[k]]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int)),
    decreases n,
{
    if n == 0 {
        assert(of.take(0) =~= Seq::<T>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_each_one(k, f, of);
        assert(f(k as int) == Ok::<Seq<T>, Stop>(seq![of[k as int]]));
        assert(of.take(k as int) + seq![of[k as int]] =~= of.take(n as int));
    }
}

/// "Each row with the new column": the term of the one column gives `values` of each row
/// that the input gives, whatever it gives of any other.
pub(super) proof fn lemma_map_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Value,
)
    requires
        p matches means::Plan::Map { input, set, keep, drop } && set.len() == 1 && keep is None
            && drop.names.len() == 0 && drop.like.len() == 0 && (table(
            w,
            *input,
            at.part(0),
        ) matches Ok(rows) ==> forall|k: int|
            0 <= k < rows.len() ==> #[trigger] term_gives(
                w,
                set[0].1,
                at.part(9).on(k as nat, rows[k].row).part(0),
                values(rows[k].row),
            )),
    ensures
        p matches means::Plan::Map { input, set, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple| Tuple { row: with(t.row, set[0].0, values(t.row)), ..t },
                ),
            ),
        },
{
    map_is(w, p, at);
    if let means::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            reveal(opentide_semantics::meaning::sets);
            reveal(opentide_semantics::nodes::map);
            let (there, made) = (at.part(9), opentide_semantics::meaning::sets(w, set));
            let terms = made.map_values(|s: (Text, Reads)| s.1);
            let f = |i: int|
                {
                    let t = rows[i];
                    match read_all(
                        made.map_values(|s: (Text, Reads)| s.1),
                        there.on(i as nat, t.row),
                    ) {
                        Err(stop) => Err(stop),
                        Ok(read) => Ok(
                            seq![
                                Tuple {
                                    row: over(
                                        staying(t.row, keep, drop),
                                        Seq::new(made.len(), |k: int| (made[k].0, read[k])),
                                    ),
                                    ..t
                                },
                            ],
                        ),
                    }
                };
            let want = rows.map_values(
                |t: Tuple| Tuple { row: with(t.row, set[0].0, values(t.row)), ..t },
            );
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
                seq![want[i]],
            ) by {
                let t = rows[i];
                let here = there.on(i as nat, t.row);
                assert(made.len() == 1);
                let one = here.part(0);
                assert(term_gives(w, set[0].1, one, values(t.row)));
                reveal(crate::told::gives);
                assert(crate::told::alike(one, one));
                assert(terms[0](one) == Ok::<Value, Stop>(values(t.row)));
                let of = seq![values(t.row)];
                assert(read_all(terms, here) == Ok::<Seq<Value>, Stop>(of)) by {
                    let g = |k: int| (terms[k])(here.part(k as nat));
                    lemma_each(1, g);
                    assert(g(0) == Ok::<Value, Stop>(values(t.row)));
                    assert(each(1, g) is Ok);
                    let got = each(1, g)->Ok_0;
                    assert(got =~= of);
                }
                lemma_stays(t.row, keep, drop);
                lemma_over_one(t.row, set[0].0, values(t.row));
                assert(Seq::new(made.len(), |k: int| (made[k].0, of[k])) =~= seq![
                    (set[0].0, values(t.row)),
                ]);
            }
            lemma_each_one(rows.len(), f, want);
            assert(want.take(rows.len() as int) =~= want);
            assert(opentide_semantics::nodes::map(rows, made, keep, drop, there) == each_row(
                rows.len(),
                f,
            ));
        }
    }
}

// What EVAL gives -------------------------------------------------------------------
/// Where a value stands in `EVAL`: no condition chooses rows.
pub(super) open spec fn plain() -> Stands {
    Stands { choosing: false, several: false, under_not: false }
}

/// The name of the column a field sets.
pub(super) open spec fn named_by(t: Told, field: Field) -> Text {
    title(t, field)->Some_0
}

/// The row that setting one column makes of a row: the column written, even where it is
/// null (the module's `map` sets it; a meaning that drops a null column reads the same,
/// `unset`).
pub(super) open spec fn field_row(
    t: Told,
    cols: Columns,
    name: Text,
    e: Expr,
    row: Record,
) -> Record {
    with(row, doubled(name), value(asked(t, cols, row), e))
}

/// The columns once one is set: the lowering writes it under its own name, of the type the
/// query says, and says of it whether it never holds a list.
pub(super) open spec fn field_cols(cols: Columns, name: Text, e: Expr, single: bool) -> Columns {
    Columns {
        known: cols.known.insert(
            name,
            super::meaning::Column { stored: doubled(name), ty: type_of(cols, e), single },
        ),
        ..cols
    }
}

/// What one field makes of a row of a table, whatever it comes behind.
pub(super) open spec fn field_tuple(t: Told, cols: Columns, name: Text, e: Expr) -> spec_fn(
    Tuple,
) -> Tuple {
    |r: Tuple| Tuple { row: field_row(t, cols, name, e, r.row), ..r }
}

/// One field of `EVAL`: each row with the column set, the same rows in the same order.
pub(super) open spec fn field_step(t: Told, name: Text, e: Expr, single: bool) -> spec_fn(
    Flow,
    Flow,
) -> bool {
    |before: Flow, after: Flow|
        {
            &&& after.cols == field_cols(before.cols, name, e, single)
            &&& after.series == before.series
            &&& after.rows == before.rows.map_values(field_tuple(t, before.cols, name, e))
        }
}

/// What comes of the tables that may come before, by the first `n` fields.
pub(super) open spec fn chained(
    may: spec_fn(Flow) -> bool,
    t: Told,
    fields: Seq<Field>,
    flags: Seq<bool>,
    n: nat,
) -> spec_fn(Flow) -> bool
    decreases n,
{
    if n == 0 || n > fields.len() || n > flags.len() {
        may
    } else {
        then(
            chained(may, t, fields, flags, (n - 1) as nat),
            field_step(t, named_by(t, fields[n - 1]), fields[n - 1].value, flags[n - 1]),
        )
    }
}

/// The columns after the first `k` fields.
pub(super) open spec fn cols_at(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
) -> Columns
    decreases k,
{
    if k == 0 || k > fields.len() || k > flags.len() {
        cols
    } else {
        field_cols(
            cols_at(t, cols, fields, flags, (k - 1) as nat),
            named_by(t, fields[k - 1]),
            fields[k - 1].value,
            flags[k - 1],
        )
    }
}

/// The rows after the first `k` fields.
pub(super) open spec fn rows_at(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
    rows: Table,
) -> Table
    decreases k,
{
    if k == 0 || k > fields.len() || k > flags.len() {
        rows
    } else {
        let c = cols_at(t, cols, fields, flags, (k - 1) as nat);
        rows_at(t, cols, fields, flags, (k - 1) as nat, rows).map_values(
            field_tuple(t, c, named_by(t, fields[k - 1]), fields[k - 1].value),
        )
    }
}

/// What the lowering and the meaning agree on in a field, before a row is read: no `*` nor
/// a map, types that the lowering reads as the meaning does, and nothing that waits.
pub(super) open spec fn field_static(cols: Columns, e: Expr) -> bool {
    &&& !written_only(e)
    &&& typed(cols, e)
    &&& proved(e)
}

/// What they agree on in a field, on a row: the part of the lowering and the meaning that
/// reads the row, and that the row with the column set keeps the columns that never hold a
/// list (where the value is no list when the column is said to hold none).
pub(super) open spec fn field_row_ok(
    t: Told,
    cols: Columns,
    name: Text,
    e: Expr,
    single: bool,
    row: Record,
) -> bool {
    let q = asked(t, cols, row);
    &&& covered(q, false, e)
    &&& steady(q, plain(), e)
    &&& (single ==> !(value(q, e) is List)) ==> singles_hold(
        asked(t, field_cols(cols, name, e, single), field_row(t, cols, name, e, row)),
    )
}

/// What the field `k` agrees on for these rows, which the first `k` fields made.
pub(super) open spec fn step_rows_ok(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: int,
    rows: Table,
) -> bool {
    let c = cols_at(t, cols, fields, flags, k as nat);
    let before = rows_at(t, cols, fields, flags, k as nat, rows);
    forall|j: int|
        0 <= j < before.len() ==> #[trigger] field_row_ok(
            t,
            c,
            named_by(t, fields[k]),
            fields[k].value,
            flags[k],
            before[j].row,
        )
}

/// What the fields agree on for the rows an input gives, step by step.
pub(super) open spec fn eval_ok(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    rows: Table,
) -> bool {
    forall|k: int|
        0 <= k < fields.len() && k < flags.len() ==> #[trigger] step_rows_ok(
            t,
            cols,
            fields,
            flags,
            k,
            rows,
        )
}

/// What each field agrees on before a row is read.
pub(super) open spec fn eval_static(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
) -> bool {
    forall|k: nat|
        k < fields.len() && k < flags.len() ==> #[trigger] field_static(
            cols_at(t, cols, fields, flags, k),
            fields[k as int].value,
        )
}

/// Whether `EVAL`'s fields agree on the rows that a plan, written as `j`, gives wherever it
/// is read.
#[verifier::opaque]
pub(super) open spec fn covers_eval(
    j: Json,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> eval_ok(
            h.t,
            cols,
            fields,
            flags,
            rows,
        ))
}

// How a plan reads the rows of another ----------------------------------------------
/// What the first `k` fields make of the table that an input gives.
pub(super) open spec fn chain_of(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
    input: Fate<Table>,
) -> Fate<Table> {
    match input {
        Err(stop) => Err(stop),
        Ok(rows) => Ok(rows_at(t, cols, fields, flags, k, rows)),
    }
}

/// Whether a plan reads, in this world and at this place, as the table of another, after
/// the first `k` fields.
pub(super) open spec fn evals_at(
    j_in: Json,
    h0: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
    p: means::Plan,
    w: World,
    at: Scope,
) -> bool {
    exists|q: means::Plan, v: World, from: Scope|
        #![trigger table(v, q, from)]
        says_plan(j_in, q) && is_read(h0, v) && table(w, p, at) == chain_of(
            h0.t,
            cols,
            fields,
            flags,
            k,
            table(v, q, from),
        )
}

/// How a plan written as `j_k` reads the table that `j_in` gives after the first `k`
/// fields: the table of one world and place is that of another, the fields made of it.
#[verifier::opaque]
pub(super) open spec fn evals_to(
    j_in: Json,
    j_k: Json,
    h0: How,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(j_k, p) && is_read(h, w) ==> #[trigger] evals_at(
            j_in,
            h0,
            cols,
            fields,
            flags,
            k,
            p,
            w,
            at,
        )
}

/// A plan reads its own table after no fields.
pub(super) proof fn lemma_evals_base(
    j: Json,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
)
    ensures
        evals_to(j, j, h, h, cols, fields, flags, 0),
{
    reveal(evals_to);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] evals_at(
        j,
        h,
        cols,
        fields,
        flags,
        0,
        p,
        w,
        at,
    ) by {
        let (q, v, from) = (p, w, at);
        match table(v, q, from) {
            Err(_) => {},
            Ok(rows) => {
                assert(rows_at(h.t, cols, fields, flags, 0, rows) == rows);
            },
        }
        assert(table(w, p, at) == chain_of(h.t, cols, fields, flags, 0, table(v, q, from)));
    }
}

/// What stands beside a node, as its place, changes nothing.
pub(super) proof fn lemma_evals_dressed(
    j_in: Json,
    r: Json,
    node: Json,
    h0: How,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
)
    requires
        dressed(r, node),
        evals_to(j_in, node, h0, h, cols, fields, flags, k),
    ensures
        evals_to(j_in, r, h0, h, cols, fields, flags, k),
{
    reveal(evals_to);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(h, w) implies #[trigger] evals_at(
        j_in,
        h0,
        cols,
        fields,
        flags,
        k,
        p,
        w,
        at,
    ) by {
        lemma_dressed_plan(r, node, p);
        assert(says_plan(node, p));
    }
}

/// A plan with a name reads, where it is named, as the plan it names.
pub(super) proof fn lemma_evals_named(
    j_in: Json,
    j_k: Json,
    r: Json,
    name: Text,
    h0: How,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
)
    requires
        refers(r, name),
        evals_to(j_in, j_k, h0, h, cols, fields, flags, k),
    ensures
        evals_to(
            j_in,
            r,
            h0,
            How { t: h.t, named: h.named.push((name, j_k)) },
            cols,
            fields,
            flags,
            k,
        ),
{
    reveal(evals_to);
    let more = How { t: h.t, named: h.named.push((name, j_k)) };
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(more, w) implies #[trigger] evals_at(
        j_in,
        h0,
        cols,
        fields,
        flags,
        k,
        p,
        w,
        at,
    ) by {
        lemma_reads_ref(r, name, p);
        let last = h.named.len() as int;
        assert(more.named[last] == (name, j_k));
        assert(w.module.plans.contains_key(name) && says_plan(j_k, w.module.plans[name]));
        lemma_ref_tells(w, p, at);
        let below = Scope { site: at.site.at(Crumb::Plan(name)), ..at };
        assert forall|i: int| 0 <= i < h.named.len() implies w.deeper().module.plans.contains_key(
            (#[trigger] h.named[i]).0,
        ) && says_plan(h.named[i].1, w.deeper().module.plans[h.named[i].0]) by {
            assert(more.named[i] == h.named[i]);
        }
        assert(is_read(h, w.deeper()));
        let inner = w.module.plans[name];
        assert(says_plan(j_k, inner));
        assert(evals_at(j_in, h0, cols, fields, flags, k, inner, w.deeper(), below));
        let (q, v, from) = choose|q: means::Plan, v: World, from: Scope|
            says_plan(j_in, q) && is_read(h0, v) && table(w.deeper(), inner, below) == chain_of(
                h0.t,
                cols,
                fields,
                flags,
                k,
                table(v, q, from),
            );
        assert(table(w, p, at) == chain_of(h0.t, cols, fields, flags, k, table(v, q, from)));
    }
}

/// A plan reads as it did where the session has more plans in front of those it had.
pub(super) proof fn lemma_evals_more(
    j_in: Json,
    j_k: Json,
    h0: How,
    h: How,
    more: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        evals_to(j_in, j_k, h0, h, cols, fields, flags, k),
    ensures
        evals_to(j_in, j_k, h0, more, cols, fields, flags, k),
{
    reveal(evals_to);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j_k, p) && is_read(more, w) implies #[trigger] evals_at(
        j_in,
        h0,
        cols,
        fields,
        flags,
        k,
        p,
        w,
        at,
    ) by {
        assert forall|i: int| 0 <= i < h.named.len() implies w.module.plans.contains_key(
            (#[trigger] h.named[i]).0,
        ) && says_plan(h.named[i].1, w.module.plans[h.named[i].0]) by {
            assert(more.named[i] == h.named[i]);
        }
        assert(is_read(h, w));
    }
}

// One field --------------------------------------------------------------------------
/// Two ways to say what a row becomes, which agree on each row, make the same table.
proof fn lemma_map_pointwise(rows: Table, f: spec_fn(Tuple) -> Tuple, g: spec_fn(Tuple) -> Tuple)
    requires
        forall|x: Tuple| #[trigger] f(x) == g(x),
    ensures
        rows.map_values(f) == rows.map_values(g),
{
    assert(rows.map_values(f) =~= rows.map_values(g));
}

/// Where the table that a plan gives comes from, after the first `k` fields.
pub(super) proof fn lemma_found(
    j_in: Json,
    h0: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
    q: means::Plan,
    w: World,
    from: Scope,
) -> (found: (World, means::Plan, Scope, Table))
    requires
        evals_at(j_in, h0, cols, fields, flags, k, q, w, from),
        table(w, q, from) matches Ok(_),
    ensures
        says_plan(j_in, found.1),
        is_read(h0, found.0),
        table(found.0, found.1, found.2) == Ok::<Table, Stop>(found.3),
        table(w, q, from) == Ok::<Table, Stop>(rows_at(h0.t, cols, fields, flags, k, found.3)),
{
    let (p_in, v, at2) = choose|p_in: means::Plan, v: World, at2: Scope|
        says_plan(j_in, p_in) && is_read(h0, v) && table(w, q, from) == chain_of(
            h0.t,
            cols,
            fields,
            flags,
            k,
            table(v, p_in, at2),
        );
    match table(v, p_in, at2) {
        Err(_) => {
            assert(chain_of(h0.t, cols, fields, flags, k, table(v, p_in, at2)) is Err);
        },
        Ok(_) => {},
    }
    let rows0 = table(v, p_in, at2)->Ok_0;
    (v, p_in, at2, rows0)
}

/// What the value of a field is on one row: the term gives it, and where the column is
/// said to hold no list, it is none.
#[verifier::spinoff_prover]
proof fn lemma_worth_row(
    l: Lower<'_>,
    r: Val,
    term: crate::form::Term,
    made1: means::Term,
    h: How,
    w: World,
    here: Scope,
    c_k: Columns,
    name: Text,
    e: Expr,
    flag: bool,
    row: Record,
)
    requires
        h.t.text == l.text@,
        l.aggs is None,
        cols_of(l.env) == c_k,
        is_read(h, w),
        here.row == row,
        singles_hold(asked(h.t, c_k, row)),
        field_row_ok(h.t, c_k, name, e, flag, row),
        field_static(c_k, e),
        gives_expr(l, r, e, plain()),
        r.one == flag,
        r.term == term,
        says_term(term.formal(), made1),
    ensures
        term_gives(w, made1, here, value(asked(h.t, c_k, row), e)),
        flag ==> !(value(asked(h.t, c_k, row), e) is List),
{
    let qq = asked(h.t, c_k, row);
    assert(fits(l, qq, w, here));
    assert(covered(qq, false, e) && steady(qq, plain(), e));
    assert(crate::told::filled::stays_worth(w, r.term, here, value(qq, e)));
    assert(crate::told::filled::elsewhere(here, here));
    assert(worth(w, term, here, value(qq, e)));
}

/// What the value of a field is, on each row that its input gives.
proof fn lemma_field_worth(
    l: Lower<'_>,
    r: Val,
    term: crate::form::Term,
    made1: means::Term,
    h: How,
    w: World,
    at: Scope,
    c_k: Columns,
    name: Text,
    e: Expr,
    flag: bool,
    rows: Table,
)
    requires
        h.t.text == l.text@,
        l.aggs is None,
        cols_of(l.env) == c_k,
        is_read(h, w),
        singles(h.t, c_k, rows),
        forall|j: int|
            0 <= j < rows.len() ==> field_row_ok(h.t, c_k, name, e, flag, (#[trigger] rows[j]).row),
        field_static(c_k, e),
        gives_expr(l, r, e, plain()),
        r.one == flag,
        r.term == term,
        says_term(term.formal(), made1),
    ensures
        forall|j: int|
            0 <= j < rows.len() ==> #[trigger] term_gives(
                w,
                made1,
                at.part(9).on(j as nat, rows[j].row).part(0),
                value(asked(h.t, c_k, rows[j].row), e),
            ),
        forall|j: int|
            0 <= j < rows.len() ==> (flag ==> !(value(
                asked(h.t, c_k, #[trigger] rows[j].row),
                e,
            ) is List)),
{
    assert forall|j: int| 0 <= j < rows.len() implies #[trigger] term_gives(
        w,
        made1,
        at.part(9).on(j as nat, rows[j].row).part(0),
        value(asked(h.t, c_k, rows[j].row), e),
    ) by {
        let here = at.part(9).on(j as nat, rows[j].row).part(0);
        assert(singles_hold(asked(h.t, c_k, rows[j].row)));
        lemma_worth_row(l, r, term, made1, h, w, here, c_k, name, e, flag, rows[j].row);
    }
    assert forall|j: int| 0 <= j < rows.len() implies (flag ==> !(value(
        asked(h.t, c_k, #[trigger] rows[j].row),
        e,
    ) is List)) by {
        let here = at.part(9).on(j as nat, rows[j].row).part(0);
        assert(singles_hold(asked(h.t, c_k, rows[j].row)));
        lemma_worth_row(l, r, term, made1, h, w, here, c_k, name, e, flag, rows[j].row);
    }
}

/// What a `map` of one field makes of the table of a world that reads the plan below it:
/// everything `EVAL`'s step says.
pub(super) proof fn lemma_field_rows(
    l: Lower<'_>,
    r: Val,
    own: String,
    term: crate::form::Term,
    j_in: Json,
    input: Json,
    node: Json,
    h0: How,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
    series: bool,
    may: spec_fn(Flow) -> bool,
    p: means::Plan,
    w: World,
    at: Scope,
) -> (found: (World, means::Plan, Scope, Table))
    requires
        k < fields.len(),
        k < flags.len(),
        h.t == h0.t,
        h0.named.is_prefix_of(h.named),
        h.t.text == l.text@,
        l.aggs is None,
        cols_of(l.env) == cols_at(h.t, cols, fields, flags, k),
        gives(input, h, cols_of(l.env), series, may),
        evals_to(j_in, input, h0, h, cols, fields, flags, k),
        covers_eval(j_in, h0, cols, fields, flags),
        eval_static(h.t, cols, fields, flags),
        gives_expr(l, r, fields[k as int].value, plain()),
        r.one == flags[k as int],
        r.term == term,
        own@ == doubled(named_by(h.t, fields[k as int])),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(seq![(own, term)]))]),
        says_plan(node, p),
        is_read(h, w),
    ensures
        says_plan(j_in, found.1),
        is_read(h0, found.0),
        table(found.0, found.1, found.2) == Ok::<Table, Stop>(found.3),
        table(w, p, at) == Ok::<Table, Stop>(rows_at(h0.t, cols, fields, flags, k + 1, found.3)),
        singles(
            h.t,
            cols_at(h.t, cols, fields, flags, k + 1),
            rows_at(h0.t, cols, fields, flags, k + 1, found.3),
        ),
        then(
            may,
            field_step(
                h.t,
                named_by(h.t, fields[k as int]),
                fields[k as int].value,
                flags[k as int],
            ),
        )(
            Flow {
                cols: cols_at(h.t, cols, fields, flags, k + 1),
                rows: rows_at(h0.t, cols, fields, flags, k + 1, found.3),
                series,
            },
        ),
{
    reveal(gives);
    reveal(covers_eval);
    let t = h.t;
    let e = fields[k as int].value;
    let name = named_by(t, fields[k as int]);
    let flag = flags[k as int];
    let c_k = cols_of(l.env);
    let c_next = cols_at(t, cols, fields, flags, k + 1);
    assert(c_next == field_cols(c_k, name, e, flag));
    lemma_map_names(input, each_pair(seq![(own, term)]), node, p);
    let q = *p->Map_input;
    let made = p->Map_set;
    assert(says_plan(input, q));
    assert(super::staged::gives_so(q, h, w, at.part(0), c_k, series, may));
    let rows = table(w, q, at.part(0))->Ok_0;
    assert(evals_at(j_in, h0, cols, fields, flags, k, q, w, at.part(0))) by {
        reveal(evals_to);
    }
    let found = lemma_found(j_in, h0, cols, fields, flags, k, q, w, at.part(0));
    let (v, p_in, at2, rows0) = found;
    assert(rows == rows_at(t, cols, fields, flags, k, rows0));
    assert(eval_ok(t, cols, fields, flags, rows0));
    assert(step_rows_ok(t, cols, fields, flags, k as int, rows0));
    assert(field_static(c_k, e));
    let values = |row: Record| value(asked(t, c_k, row), e);
    assert forall|j: int| 0 <= j < rows.len() implies field_row_ok(
        t,
        c_k,
        name,
        e,
        flag,
        (#[trigger] rows[j]).row,
    ) by {
        assert(step_rows_ok(t, cols, fields, flags, k as int, rows0));
    }
    let set_json = each_pair(seq![(own, term)]);
    assert(set_json == Json::List(seq![pair((own, term))])) by {
        assert(seq![(own, term)].map_values(|one: (String, crate::form::Term)| pair(one)) =~= seq![
            pair((own, term)),
        ]);
    }
    assert(made.len() == 1);
    let all0 = pair((own, term));
    assert(seq![all0][0] == all0);
    assert(all0 == Json::List(seq![Json::Str(own@), term.formal()]));
    assert(made[0].0 == own@ && says_term(term.formal(), made[0].1));
    assert(field_static(c_k, e));
    lemma_field_worth(l, r, term, made[0].1, h, w, at, c_k, name, e, flag, rows);
    lemma_map_rows(w, p, at, values);
    let f_made = |t2: Tuple| Tuple { row: with(t2.row, made[0].0, values(t2.row)), ..t2 };
    let f_step = field_tuple(t, c_k, name, e);
    assert forall|x: Tuple| #[trigger] f_made(x) == f_step(x) by {
        assert(made[0].0 == doubled(name));
    }
    lemma_map_pointwise(rows, f_made, f_step);
    let after_rows = rows.map_values(f_step);
    assert(rows_at(t, cols, fields, flags, k + 1, rows0) == after_rows);
    assert(table(w, p, at) == Ok::<Table, Stop>(after_rows));
    // what the new rows keep
    let all_in = rows;
    assert forall|j: int| 0 <= j < after_rows.len() implies singles_hold(
        asked(t, c_next, (#[trigger] after_rows[j]).row),
    ) by {
        let row = rows[j].row;
        let qq = asked(t, c_k, row);
        assert(field_row_ok(t, c_k, name, e, flag, row));
        assert(flag ==> !(value(qq, e) is List));
        assert(after_rows[j] == f_step(rows[j]));
    }
    assert(singles(t, c_next, after_rows));
    let before = Flow { cols: c_k, rows, series };
    let after = Flow { cols: c_next, rows: after_rows, series };
    assert(may(before));
    assert(field_step(t, name, e, flag)(before, after));
    assert(then(may, field_step(t, name, e, flag))(after));
    found
}

/// One field of `EVAL`, set by a `map` over a plan that gives: it gives each row with the
/// column.
pub(super) proof fn lemma_field(
    l: Lower<'_>,
    r: Val,
    own: String,
    term: crate::form::Term,
    j_in: Json,
    input: Json,
    node: Json,
    h0: How,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        k < fields.len(),
        k < flags.len(),
        h.t == h0.t,
        h0.named.is_prefix_of(h.named),
        h.t.text == l.text@,
        l.aggs is None,
        cols_of(l.env) == cols_at(h.t, cols, fields, flags, k),
        gives(input, h, cols_of(l.env), series, may),
        evals_to(j_in, input, h0, h, cols, fields, flags, k),
        covers_eval(j_in, h0, cols, fields, flags),
        eval_static(h.t, cols, fields, flags),
        gives_expr(l, r, fields[k as int].value, plain()),
        r.one == flags[k as int],
        r.term == term,
        own@ == doubled(named_by(h.t, fields[k as int])),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(seq![(own, term)]))]),
    ensures
        gives(
            node,
            h,
            cols_at(h.t, cols, fields, flags, k + 1),
            series,
            then(
                may,
                field_step(
                    h.t,
                    named_by(h.t, fields[k as int]),
                    fields[k as int].value,
                    flags[k as int],
                ),
            ),
        ),
        evals_to(j_in, node, h0, h, cols, fields, flags, k + 1),
{
    let t = h.t;
    let c_next = cols_at(t, cols, fields, flags, k + 1);
    let step = then(
        may,
        field_step(t, named_by(t, fields[k as int]), fields[k as int].value, flags[k as int]),
    );
    reveal(gives);
    reveal(evals_to);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] super::staged::gives_so(
        p,
        h,
        w,
        at,
        c_next,
        series,
        step,
    ) by {
        let found = lemma_field_rows(
            l,
            r,
            own,
            term,
            j_in,
            input,
            node,
            h0,
            h,
            cols,
            fields,
            flags,
            k,
            series,
            may,
            p,
            w,
            at,
        );
    }
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] evals_at(
        j_in,
        h0,
        cols,
        fields,
        flags,
        k + 1,
        p,
        w,
        at,
    ) by {
        let found = lemma_field_rows(
            l,
            r,
            own,
            term,
            j_in,
            input,
            node,
            h0,
            h,
            cols,
            fields,
            flags,
            k,
            series,
            may,
            p,
            w,
            at,
        );
        let (v, p_in, at2, rows0) = found;
        assert(table(w, p, at) == chain_of(h0.t, cols, fields, flags, k + 1, table(v, p_in, at2)));
    }
}

// The loop of EVAL ------------------------------------------------------------------
/// What the premises of the contract of `eval` say of how it is read.
pub(super) open spec fn eval_given(h: How, start: Lower<'_>, fields: Seq<Field>) -> bool {
    &&& h.t.text == start.text@
    &&& h.named == start.s.named()
    &&& start.aggs is None
    &&& all_titled(h.t, fields)
    &&& all_values_proved(fields)
}

/// The columns of the lowering after `i` fields, whatever the fields after set.
pub(super) open spec fn inv_cols(
    start: Lower<'_>,
    cur: Lower<'_>,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
) -> bool {
    forall|f: Seq<bool>, t: Told|
        #![trigger cols_at(t, cols_of(start.env), fields, f, i)]
        f.len() == fields.len() && f.take(i as int) == flags && t.text == start.text@
            && start.aggs is None && eval_static(t, cols_of(start.env), fields, f)
            && all_values_proved(fields) ==> cols_of(cur.env) == cols_at(
            t,
            cols_of(start.env),
            fields,
            f,
            i,
        )
}

/// Whether no part of any field's value waits.
pub(super) open spec fn all_values_proved(fields: Seq<Field>) -> bool {
    forall|k: int| 0 <= k < fields.len() ==> proved((#[trigger] fields[k]).value)
}

/// What the plan after `i` fields gives, and how it reads the table of the input.
pub(super) open spec fn inv_gives(
    start: Lower<'_>,
    cur: Lower<'_>,
    input: Json,
    plan: Json,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
) -> bool {
    forall|f: Seq<bool>, h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols_of(start.env), series, may), eval_static(h.t, cols_of(start.env), fields, f)]
        f.len() == fields.len() && f.take(i as int) == flags && eval_given(h, start, fields)
            && gives(input, h, cols_of(start.env), series, may) && eval_static(
            h.t,
            cols_of(start.env),
            fields,
            f,
        ) && covers_eval(input, h, cols_of(start.env), fields, f) ==> {
            let h2 = How { t: h.t, named: cur.s.named() };
            &&& gives(plan, h2, cols_of(cur.env), series, chained(may, h.t, fields, f, i))
            &&& evals_to(input, plan, h, h2, cols_of(start.env), fields, f, i)
        }
}

/// Before any field, the plan is the input.
pub(super) proof fn lemma_eval_start(start: Lower<'_>, input: Json, fields: Seq<Field>)
    ensures
        inv_cols(start, start, fields, Seq::empty(), 0),
        inv_gives(start, start, input, input, fields, Seq::empty(), 0),
{
    assert forall|f: Seq<bool>, t: Told|
        f.len() == fields.len() && f.take(0) == Seq::<bool>::empty() && t.text == start.text@
            && start.aggs is None && eval_static(t, cols_of(start.env), fields, f)
            && all_values_proved(fields) implies cols_of(start.env) == #[trigger] cols_at(
        t,
        cols_of(start.env),
        fields,
        f,
        0,
    ) by {}
    assert forall|f: Seq<bool>, h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols_of(start.env), series, may), eval_static(h.t, cols_of(start.env), fields, f)]
        f.len() == fields.len() && f.take(0) == Seq::<bool>::empty() && eval_given(h, start, fields)
            && gives(input, h, cols_of(start.env), series, may) && eval_static(
            h.t,
            cols_of(start.env),
            fields,
            f,
        ) && covers_eval(input, h, cols_of(start.env), fields, f) implies {
        let h2 = How { t: h.t, named: start.s.named() };
        &&& gives(input, h2, cols_of(start.env), series, chained(may, h.t, fields, f, 0))
        &&& evals_to(input, input, h, h2, cols_of(start.env), fields, f, 0)
    } by {
        let h2 = How { t: h.t, named: start.s.named() };
        assert(h2 == h);
        lemma_evals_base(input, h, cols_of(start.env), fields, f);
    }
}

/// What one more flag says of the flags before it.
proof fn lemma_take_push(f: Seq<bool>, flags: Seq<bool>, flag: bool, i: nat)
    requires
        f.len() > i,
        flags.len() == i,
        f.take((i + 1) as int) == flags.push(flag),
    ensures
        f.take(i as int) == flags,
        f[i as int] == flag,
{
    assert(f.take(i as int) =~= flags) by {
        assert forall|j: int| 0 <= j < i implies f.take(i as int)[j] == flags[j] by {
            assert(f.take((i + 1) as int)[j] == flags.push(flag)[j]);
        }
    }
    assert(f.take((i + 1) as int)[i as int] == f[i as int]);
    assert(f.take((i + 1) as int)[i as int] == flags.push(flag)[i as int]);
}

/// One field of the loop: from what holds before it to what holds after.
pub(super) proof fn lemma_eval_step(
    start: Lower<'_>,
    before: Lower<'_>,
    mid: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    made: super::expr::Column,
    own: String,
    term: crate::form::Term,
    name: Text,
    input: Json,
    current: Json,
    node: Json,
    placed: Json,
    next: Json,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
)
    requires
        i < fields.len(),
        flags.len() == i,
        // what held before the field
        inv_cols(start, before, fields, flags, i),
        inv_gives(start, before, input, current, fields, flags, i),
        extends(start, before),
        before.text@ == start.text@,
        (before.aggs is None) == (start.aggs is None),
        // its value
        extends(before, mid),
        mid.text@ == before.text@,
        (mid.aggs is None) == (before.aggs is None),
        mid.env == before.env,
        proved(fields[i as int].value) ==> gives_expr(before, r, fields[i as int].value, plain()),
        // its name, the column, the map that sets it
        forall|t: Told| t.text == start.text@ ==> named_by(t, fields[i as int]) == name,
        own@ == doubled(name),
        r.term == term,
        made.stored@ == doubled(name),
        made.ty == r.ty,
        made.one == r.one,
        is_node(node, "map"@, seq![("input"@, current), ("set"@, each_pair(seq![(own, term)]))]),
        dressed(placed, node),
        // the columns after it
        super::fits::known_of(after.env.columns.0@) == super::fits::known_of(
            mid.env.columns.0@,
        ).insert(name, super::fits::column_of(made)),
        after.env.open == mid.env.open,
        after.env.ecs == mid.env.ecs,
        after.env.clock == mid.env.clock,
        // the plan after it is named or not
        next == placed && after.s.named() == mid.s.named() || exists|nm: Text|
            after.s.named() == mid.s.named().push((nm, placed)) && #[trigger] refers(next, nm),
        after.text@ == mid.text@,
        (after.aggs is None) == (mid.aggs is None),
    ensures
        inv_cols(start, after, fields, flags.push(r.one), i + 1),
        inv_gives(start, after, input, next, fields, flags.push(r.one), i + 1),
        extends(start, after),
        after.text@ == start.text@,
        (after.aggs is None) == (start.aggs is None),
{
    let n = fields.len();
    let e = fields[i as int].value;
    let flag = r.one;
    let flags2 = flags.push(flag);
    let cols0 = cols_of(start.env);
    lemma_extends_trans(start, before, mid);
    assert(extends(mid, after)) by {
        if !(next == placed && after.s.named() == mid.s.named()) {
            let nm = choose|nm: Text|
                after.s.named() == mid.s.named().push((nm, placed)) && #[trigger] refers(next, nm);
            assert(mid.s.named().push((nm, placed)).subrange(0, mid.s.named().len() as int)
                =~= mid.s.named());
        } else {
            assert(mid.s.named().subrange(0, mid.s.named().len() as int) =~= mid.s.named());
        }
    }
    lemma_extends_trans(start, mid, after);
    // the columns
    assert forall|f: Seq<bool>, t: Told|
        f.len() == n && f.take((i + 1) as int) == flags2 && t.text == start.text@
            && start.aggs is None && eval_static(t, cols0, fields, f) && all_values_proved(
            fields,
        ) implies cols_of(after.env) == #[trigger] cols_at(t, cols0, fields, f, i + 1) by {
        lemma_take_push(f, flags, flag, i);
        assert(cols_of(before.env) == cols_at(t, cols0, fields, f, i));
        assert(field_static(cols_at(t, cols0, fields, f, i), e));
        assert(gives_expr(before, r, e, plain()));
        assert(before.aggs is None);
        assert(r.ty == type_of(cols_of(before.env), e));
        let c = cols_of(before.env);
        assert(cols_at(t, cols0, fields, f, i + 1) == field_cols(c, name, e, flag));
        assert(cols_of(after.env).known =~= field_cols(c, name, e, flag).known);
    }
    // what the plan gives
    assert forall|f: Seq<bool>, h: How, series: bool, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols0, series, may), eval_static(h.t, cols0, fields, f)]
        f.len() == n && f.take((i + 1) as int) == flags2 && eval_given(h, start, fields) && gives(
            input,
            h,
            cols0,
            series,
            may,
        ) && eval_static(h.t, cols0, fields, f) && covers_eval(input, h, cols0, fields, f) implies {
        let h2 = How { t: h.t, named: after.s.named() };
        &&& gives(next, h2, cols_of(after.env), series, chained(may, h.t, fields, f, i + 1))
        &&& evals_to(input, next, h, h2, cols0, fields, f, i + 1)
    } by {
        lemma_take_push(f, flags, flag, i);
        let t = h.t;
        let h_i = How { t, named: before.s.named() };
        let h_m = How { t, named: mid.s.named() };
        // what held before
        assert(gives(current, h_i, cols_of(before.env), series, chained(may, t, fields, f, i)));
        assert(evals_to(input, current, h, h_i, cols0, fields, f, i));
        lemma_gives_more(
            current,
            h_i,
            h_m,
            cols_of(before.env),
            series,
            chained(may, t, fields, f, i),
        );
        lemma_evals_more(input, current, h, h_i, h_m, cols0, fields, f, i);
        assert(cols_of(before.env) == cols_at(t, cols0, fields, f, i));
        assert(proved(e));
        lemma_field(
            before,
            r,
            own,
            term,
            input,
            current,
            node,
            h,
            h_m,
            cols0,
            fields,
            f,
            i,
            series,
            may2(may, t, fields, f, i),
        );
        let c_next = cols_at(t, cols0, fields, f, i + 1);
        assert(cols_of(after.env) == c_next);
        let may_next = chained(may, t, fields, f, i + 1);
        lemma_gives_dressed(placed, node, h_m, c_next, series, may_next);
        lemma_evals_dressed(input, placed, node, h, h_m, cols0, fields, f, i + 1);
        if next == placed && after.s.named() == mid.s.named() {
            assert(h_m == How { t, named: after.s.named() });
        } else {
            let nm = choose|nm: Text|
                after.s.named() == mid.s.named().push((nm, placed)) && #[trigger] refers(next, nm);
            lemma_gives_named(placed, next, nm, h_m, c_next, series, may_next);
            lemma_evals_named(input, placed, next, nm, h, h_m, cols0, fields, f, i + 1);
        }
    }
}

/// What may come before the field `i`.
pub(super) open spec fn may2(
    may: spec_fn(Flow) -> bool,
    t: Told,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
) -> spec_fn(Flow) -> bool {
    chained(may, t, fields, flags, i)
}

} // verus!
