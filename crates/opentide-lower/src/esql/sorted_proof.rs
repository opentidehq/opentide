//! What `SORT`, `LIMIT` and the limit that ends a query need of the frame.
//!
//! A module's table is in no order until a node reads one, so `SORT` writes its keys in
//! columns of the module's own (`$sort.1`, `$sort.2`, …) and the next cut reads them.
//! [`turned`] says that: the table a plan gives, put in any order that these columns
//! allow and with them taken away, is one the query may have there. With no key it is
//! any order at all, which is what a query has before a `SORT`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Expr, Says};
use opentide_semantics::env::{Scope, Table, is_order, taken};
use opentide_semantics::json as formal;
use opentide_semantics::json::Json;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, one};
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

use super::columns_proof::{tidy, tidy_row};
use super::fits::{singles_hold, whole_literal};
use super::meaning::{self, Columns};
use super::staged::{How, gives, gives_so, is_read, singles, then};
use super::stages::{Flow, Told, asked, limit_command, of_events, on, row_limit, taken_first};
use crate::form::{Choice, Order, Term, Value as _};
use crate::made::nodes::lemma_set;
use crate::made::nodes::{
    by_whom, is_node, lemma_count, lemma_keep_says, lemma_order, lemma_order_key,
};
use crate::made::{says_plan, says_term};
use crate::told::first_in;
use crate::told::gives as term_gives;
use crate::told::lemma_plain_gives;
use crate::told::plans::lemma_node;
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_on};

verus! {

/// The columns a `SORT` put its keys in, first the one that counts most.
pub(super) type Turns = Seq<(Text, Dir, Place)>;

/// Whether a column of a module's rows is one that a `SORT` put a key in.
pub(super) open spec fn sort_column(s: Text) -> bool {
    "$sort."@.is_prefix_of(s)
}

/// Whether a column is one of the module's own that no event has: a key of a `SORT`, or an
/// aggregate that stands beside the rows.
pub(super) open spec fn is_own(s: Text) -> bool {
    sort_column(s) || "$agg."@.is_prefix_of(s)
}

/// A row without the columns that a `SORT` put its keys in.
pub(super) open spec fn unsorted(row: Record) -> Record {
    row.filter(|c: (Text, Value)| !sort_column(c.0))
}

/// The keys of a row, as a node reads them.
pub(super) open spec fn turn_values(by: Turns) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(by.len(), |k: int| one(column(Value::Map(row), by[k].0)))
}

/// The direction of each key, and where a null stands.
pub(super) open spec fn ways(by: Turns) -> Seq<(Dir, Place)> {
    Seq::new(by.len(), |k: int| (by[k].1, by[k].2))
}

/// Whether these are the places of the rows in an order that the keys allow.
pub(super) open spec fn allowed(by: Turns, rows: Table, found: Seq<int>) -> bool {
    is_order(found, rows.len()) && is_sorted(rows, found, ways(by), turn_values(by))
}

/// The rows in this order, as the query has them: without the columns of the keys.
pub(super) open spec fn in_turn(rows: Table, found: Seq<int>) -> Table {
    found.map_values(|i: int| of_events(rows[i], unsorted(rows[i].row)))
}

/// The tables that, in each order their keys allow, are ones `may` allows.
pub(super) open spec fn turned(by: Turns, may: spec_fn(Flow) -> bool) -> spec_fn(Flow) -> bool {
    |f: Flow|
        forall|found: Seq<int>| #[trigger]
            allowed(by, f.rows, found) ==> may(Flow { rows: in_turn(f.rows, found), ..f })
}

/// What an order of a draft says: a column for each key, with its direction and the
/// place of a null.
pub(super) open spec fn order_says(of: Order, by: Turns) -> bool {
    &&& of.0@.len() == by.len()
    &&& forall|i: int|
        #![trigger of.0@[i]]
        0 <= i < by.len() ==> {
            &&& forall|x: means::Term| #[trigger]
                says_term(of.0@[i].0.formal(), x) ==> x == means::Term::Field(by[i].0, None)
            &&& of.0@[i].1.formal() == by[i].1.formal()
            &&& of.0@[i].2.formal() == by[i].2.formal()
        }
}

/// A `LIMIT` with nothing after `BY`.
pub(super) open spec fn limit_step(t: Told, count: Expr) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| limit_command(t, count, Seq::empty(), before, after)
}

/// The first `n` rows, as the end of a query takes them.
pub(super) open spec fn first_step(n: int) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| after == (Flow { rows: taken_first(before.rows, n), ..before })
}

/// Whether no table that `may` allows has more rows.
pub(super) open spec fn at_most_rows(may: spec_fn(Flow) -> bool, n: nat) -> bool {
    forall|f: Flow| #[trigger] may(f) ==> f.rows.len() <= n
}

/// The number that a `LIMIT` writes, as [`row_limit`] reads it.
pub(super) proof fn lemma_limit_number(t: Told, cols: Columns, count: Expr, n: int)
    requires
        count.says is Number,
        whole_literal(count) == Some(n),
        n >= 0,
    ensures
        row_limit(t, cols, count) == Some(n),
{
    let q = asked(t, cols, Seq::empty());
    if let Says::Number(s) = count.says {
        assert(meaning::value(q, count) == meaning::written_number(s@, false));
    }
}

/// Whether a plan is the `keep` of the first `n` rows of what `input` says, in the order
/// of these columns.
pub(super) open spec fn keep_read(p: means::Plan, input: Json, by: Turns, n: u32) -> bool {
    match p {
        means::Plan::Keep { input: q, n: most, per, order, ties, past } => {
            &&& says_plan(input, *q)
            &&& most == means::Choice::Set(n as nat)
            &&& per.terms.len() == 0
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& order is Set
            &&& order->Set_0.len() == by.len()
            &&& forall|i: int|
                0 <= i < by.len() ==> {
                    &&& (#[trigger] order->Set_0[i]).by == means::Term::Field(by[i].0, None)
                    &&& order->Set_0[i].dir == means::Choice::Set(by[i].1)
                    &&& order->Set_0[i].missing == means::Choice::Set(by[i].2)
                }
        },
        _ => false,
    }
}

/// What a `keep` with no `per` and an order of columns is read as.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keep_names(
    input: Json,
    count: Json,
    order: Order,
    by: Turns,
    n: u32,
    j: Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        count == n.formal() || exists|who: crate::form::From| count == by_whom(n.formal(), who),
        order_says(order, by),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, count),
                ("per"@, Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        keep_read(p, input, by, n),
{
    letters!["node" "input" "n" "per" "order" "ties" "past" "missing_key" "list_key" "keep"];
    let of = seq![
        ("input"@, input),
        ("n"@, count),
        ("per"@, Json::List(Seq::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(j, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "order"@);
    lemma_keep_says(j, p);
    lemma_count(n, p->Keep_n);
    lemma_order(order, p->Keep_order);
    let keys = p->Keep_order->Set_0;
    assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] keys[i]).by == means::Term::Field(
        by[i].0,
        None,
    ) && keys[i].dir == means::Choice::Set(by[i].1) && keys[i].missing == means::Choice::Set(
        by[i].2,
    ) by {
        lemma_order_key(order.0@[i], keys[i]);
        lemma_set(by[i].1, keys[i].dir);
        lemma_set(by[i].2, keys[i].missing);
    }
}

/// The places `found` with the first of them, those that `again` counts, in its order.
pub(super) open spec fn first_again(found: Seq<int>, again: Seq<int>) -> Seq<int> {
    Seq::new(
        found.len(),
        |i: int|
            if i < again.len() {
                found[again[i]]
            } else {
                found[i]
            },
    )
}

/// The places of the first rows in another order, and of the others as they were, are
/// places of all of them.
proof fn lemma_again_order(found: Seq<int>, again: Seq<int>, len: nat)
    requires
        is_order(found, len),
        is_order(again, again.len()),
        again.len() <= len,
    ensures
        is_order(first_again(found, again), len),
{
    let whole = first_again(found, again);
    let m = again.len() as int;
    assert forall|i: int| 0 <= i < len implies 0 <= #[trigger] whole[i] < len by {
        if i < m {
            assert(0 <= again[i] < m);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < len implies #[trigger] whole[i]
        != #[trigger] whole[j] by {
        let a = if i < m {
            again[i]
        } else {
            i
        };
        let b = if j < m {
            again[j]
        } else {
            j
        };
        assert(0 <= a < len && 0 <= b < len && a != b) by {
            if i < m {
                assert(0 <= again[i] < m);
            }
            if j < m {
                assert(0 <= again[j] < m);
                assert(again[i] != again[j]);
            }
        }
        assert(whole[i] == found[a] && whole[j] == found[b]);
        if a < b {
            assert(found[a] != found[b]);
        } else {
            assert(found[b] != found[a]);
        }
    }
}

/// The rows at these places are sorted where both orders are.
proof fn lemma_again_sorted(
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    found: Seq<int>,
    n: nat,
    again: Seq<int>,
)
    requires
        is_order(found, rows.len()),
        is_sorted(rows, found, ways, values),
        is_order(again, first_in(rows, found, n).len()),
        is_sorted(first_in(rows, found, n), again, ways, values),
    ensures
        is_sorted(rows, first_again(found, again), ways, values),
{
    hide(crate::told::rows::stands);
    let out = first_in(rows, found, n);
    let whole = first_again(found, again);
    let m = again.len() as int;
    assert forall|i: int, j: int| #![trigger whole[i], whole[j]] 0 <= i < j < whole.len() implies !(
    crate::told::rows::stands(
        ways,
        as_keys(values(rows[whole[i]].row)),
        as_keys(values(rows[whole[j]].row)),
        ways.len(),
    ) is After) by {
        if i < m {
            assert(0 <= again[i] < m);
        }
        if j < m {
            assert(0 <= again[j] < m);
            assert(out[again[i]] == rows[whole[i]] && out[again[j]] == rows[whole[j]]);
        } else if i < m {
            let a = again[i];
            assert(whole[i] == found[a] && whole[j] == found[j]);
        } else {
            assert(whole[i] == found[i] && whole[j] == found[j]);
        }
    }
}

/// The first rows of a table in an order its keys allow, put in any order that the keys
/// allow, are the first rows of the table in such an order.
pub(super) proof fn lemma_first_turned(
    by: Turns,
    rows: Table,
    found: Seq<int>,
    n: nat,
    again: Seq<int>,
) -> (whole: Seq<int>)
    requires
        allowed(by, rows, found),
        allowed(by, first_in(rows, found, n), again),
    ensures
        allowed(by, rows, whole),
        in_turn(first_in(rows, found, n), again) == taken_first(in_turn(rows, whole), n as int),
{
    hide(is_sorted);
    let out = first_in(rows, found, n);
    let whole = first_again(found, again);
    lemma_again_order(found, again, rows.len());
    lemma_again_sorted(ways(by), turn_values(by), rows, found, n, again);
    let (l, r) = (in_turn(out, again), taken_first(in_turn(rows, whole), n as int));
    assert forall|i: int| 0 <= i < l.len() implies l[i] == r[i] by {
        assert(0 <= again[i] < out.len());
        assert(out[again[i]] == rows[whole[i]]);
    }
    assert(l =~= r);
    whole
}

/// The first rows of what a plan gives, in the order of its keys.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_first(
    input: Json,
    count: Json,
    order: Order,
    by: Turns,
    n: u32,
    node: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        count == n.formal() || exists|who: crate::form::From| count == by_whom(n.formal(), who),
        order_says(order, by),
        is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, count),
                ("per"@, Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        gives(node, h, cols, series, turned(by, then(may, first_step(n as int)))),
        tidy(input, h, cols) ==> tidy(node, h, cols),
{
    hide(tidy_row);
    reveal(gives);
    reveal(tidy);
    let next = then(may, first_step(n as int));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        turned(by, next),
    ) && (tidy(input, h, cols) ==> forall|i: int|
        0 <= i < table(w, p, at)->Ok_0.len() ==> tidy_row(
            cols,
            (#[trigger] table(w, p, at)->Ok_0[i]).row,
        )) by {
        lemma_keep_names(input, count, order, by, n, node, p);
        let q = *p->Keep_input;
        let keys = p->Keep_order->Set_0;
        assert(gives_so(q, h, w, at.part(0), cols, series, turned(by, may)));
        let rows = table(w, q, at.part(0))->Ok_0;
        let values = turn_values(by);
        assert forall|here: Scope, k: int|
            crate::told::rows::within(here, at) && 0 <= k
                < keys.len() implies #[trigger] term_gives(
            w,
            keys[k].by,
            here,
            values(here.row)[k],
        ) by {
            lemma_plain_gives(w, keys[k].by, here, values(here.row)[k]);
        }
        lemma_keep_sorted_on(w, p, at, values, |row: Record| true);
        assert(directions(w.env, keys) =~= ways(by));
        let out = table(w, p, at)->Ok_0;
        assert(taken(w.env, p->Keep_n) == n as nat);
        let found = choose|found: Seq<int>| #[trigger]
            is_order(found, rows.len()) && is_sorted(rows, found, directions(w.env, keys), values)
                && out == first_in(rows, found, taken(w.env, p->Keep_n));
        assert(is_sorted(rows, found, ways(by), values));
        assert(allowed(by, rows, found));
        assert forall|k: int| 0 <= k < out.len() implies singles_hold(
            asked(h.t, cols, (#[trigger] out[k]).row),
        ) && (tidy(input, h, cols) ==> tidy_row(cols, out[k].row)) by {
            assert(out[k] == rows[found[k]]);
        }
        let after = Flow { cols, rows: out, series };
        assert forall|again: Seq<int>| #[trigger] allowed(by, out, again) implies next(
            Flow { rows: in_turn(out, again), ..after },
        ) by {
            let whole = lemma_first_turned(by, rows, found, n as nat, again);
            let before = Flow { cols, rows: in_turn(rows, whole), series };
            assert(turned(by, may)(Flow { cols, rows, series }));
            assert(before == Flow { rows: in_turn(rows, whole), ..Flow { cols, rows, series } });
            assert(may(before));
            assert(first_step(n as int)(before, Flow { rows: in_turn(out, again), ..after }));
        }
        assert(turned(by, next)(after));
    }
    if tidy(input, h, cols) {
        assert forall|p: means::Plan, w: World, at: Scope|
            #![trigger table(w, p, at)]
            says_plan(node, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows)
            ==> forall|i: int|
            0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row)) by {
            assert(gives_so(p, h, w, at, cols, series, turned(by, next)));
        }
    }
}

/// A plan that gives still gives where less is asked of its tables.
pub(super) proof fn lemma_gives_weaker(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    less: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, may),
        forall|f: Flow| f.cols == cols && f.series == series && may(f) ==> #[trigger] less(f),
    ensures
        gives(j, h, cols, series, less),
{
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        less,
    ) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        let rows = table(w, p, at)->Ok_0;
        assert(less(Flow { cols, rows, series }));
    }
}

/// `LIMIT n`: the first rows of what its input gives, in the order of the last `SORT`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_limit(
    input: Json,
    order: Order,
    by: Turns,
    count: Expr,
    n: u32,
    node: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        count.says is Number,
        whole_literal(count) == Some(n as int),
        order_says(order, by),
        is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n.formal()),
                ("per"@, Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        gives(node, h, cols, series, turned(by, then(may, limit_step(h.t, count)))),
        tidy(input, h, cols) ==> tidy(node, h, cols),
{
    lemma_gives_first(input, n.formal(), order, by, n, node, h, cols, series, may);
    let (a, b) = (then(may, first_step(n as int)), then(may, limit_step(h.t, count)));
    assert forall|f: Flow| #[trigger] a(f) implies b(f) by {
        let before = choose|before: Flow| #[trigger] may(before) && first_step(n as int)(before, f);
        lemma_limit_number(h.t, before.cols, count, n as int);
        assert(may(before) && limit_step(h.t, count)(before, f));
    }
    assert forall|f: Flow|
        f.cols == cols && f.series == series && turned(by, a)(f) implies #[trigger] turned(by, b)(
        f,
    ) by {
        assert forall|found: Seq<int>| #[trigger] allowed(by, f.rows, found) implies b(
            Flow { rows: in_turn(f.rows, found), ..f },
        ) by {
            assert(a(Flow { rows: in_turn(f.rows, found), ..f }));
        }
    }
    lemma_gives_weaker(node, h, cols, series, turned(by, a), turned(by, b));
}

/// What a plan gives has no more rows than the limit that ends a query keeps: that limit
/// changes nothing.
pub(super) proof fn lemma_gives_uncut(
    j: Json,
    by: Turns,
    n: int,
    most: nat,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, turned(by, may)),
        at_most_rows(may, most),
        most <= n,
    ensures
        gives(j, h, cols, series, turned(by, then(may, first_step(n)))),
{
    let next = then(may, first_step(n));
    assert forall|f: Flow| #[trigger] may(f) implies next(f) by {
        assert(first_step(n)(f, f));
    }
    assert forall|f: Flow|
        f.cols == cols && f.series == series && turned(by, may)(f) implies #[trigger] turned(
        by,
        next,
    )(f) by {
        assert forall|found: Seq<int>| #[trigger] allowed(by, f.rows, found) implies next(
            Flow { rows: in_turn(f.rows, found), ..f },
        ) by {
            assert(may(Flow { rows: in_turn(f.rows, found), ..f }));
        }
    }
    lemma_gives_weaker(j, h, cols, series, turned(by, may), turned(by, next));
}

/// After a `LIMIT` there are no more rows than it says, nor than there were before.
pub(super) proof fn lemma_limit_bounds(
    t: Told,
    count: Expr,
    n: nat,
    most: Option<nat>,
    may: spec_fn(Flow) -> bool,
)
    requires
        count.says is Number,
        whole_literal(count) == Some(n as int),
        most matches Some(m) ==> at_most_rows(may, m),
    ensures
        at_most_rows(then(may, limit_step(t, count)), n),
        most matches Some(m) ==> at_most_rows(then(may, limit_step(t, count)), m),
{
    assert forall|f: Flow| #[trigger] then(may, limit_step(t, count))(f) implies f.rows.len() <= n
        && (most matches Some(m) ==> f.rows.len() <= m) by {
        let before = choose|before: Flow| #[trigger] may(before) && limit_step(t, count)(before, f);
        lemma_limit_number(t, before.cols, count, n as int);
    }
}

} // verus!
