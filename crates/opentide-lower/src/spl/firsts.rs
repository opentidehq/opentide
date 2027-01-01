//! What a `keep` in the running order gives: the first rows of a table.
//!
//! The commands that cut a table (`head`, `sort`, `dedup`) end in a `keep` whose order is that of
//! some keys ([`keeps`]). What is proved of it: how it is read ([`lemma_reads_keep`]); and that,
//! with no `per`, its rows in any order that the keys allow are the first of all the rows in one
//! that they allow ([`lemma_first_rows`]), and with a `per` those that going through such an order
//! keeps ([`lemma_first_each_told`]); and that a table may be read in another order
//! ([`lemma_reordered`]). So a stage that reads the first rows of a table whose
//! order was cut before reads those of the table itself.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{as_keys, lacks};
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Record, Value};
use opentide_semantics::words::{Dir, KeepTies, ListKey, MissingKey, PastKeep, Place};
use vstd::prelude::*;

use super::cells::is_plain_row;
use super::flows::{
    as_told, flow_in, flowing, is_row, keys_known, lemma_a_flow, may_run, order_known, ways,
};
use super::held::Whole;
use super::meaning::Layout;
use super::meaning::stages::Flow;
use super::table::{Running, keys_of, runs_by};
use crate::form::{Term, Value as _};
use crate::made::nodes::{is_node, lemma_keep_says, lemma_order, lemma_order_key, lemma_set};
use crate::made::{each, lemma_absent, lemma_there, says_plan, says_term};
use crate::told::arranged::arranged;
use crate::told::deduped::{at_places, is_early, key_in, lemma_first_of_each_arranged};
use crate::told::first_in;
use crate::told::gives;
use crate::told::groups::{keys_by, keys_in};
use crate::told::parts::lemma_keep_first_of_each_on;
use crate::told::plans::{
    Ground, Names, ground, has_plans, lemma_table_less, lemma_table_of, table_of,
};
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_on, within};
use crate::told::windowed::{lemma_one_key, lemma_one_present, lemma_whole_ways, ones};
use crate::told::worth;

verus! {

// ---- How it is read
/// Whether a count is read as this one, whoever sets it.
pub(in crate::spl) open spec fn counts(j: formal::Json, n: nat) -> bool {
    forall|c: means::Choice<nat>| #[trigger]
        opentide_semantics::form::count(j) == Some(c) ==> c == means::Choice::Set(n)
}

/// Whether a plan's draft is a `keep` of the first `n` rows of `input`, in the order of `keys`, of
/// each `per` where there is one.
pub(in crate::spl) open spec fn keeps(
    j: formal::Json,
    input: formal::Json,
    n: nat,
    per: Seq<formal::Json>,
    missing: MissingKey,
    keys: Seq<(Term, bool)>,
) -> bool {
    exists|n_of: formal::Json, order: formal::Json|
        #![trigger counts(n_of, n), runs_by(order, keys)]
        counts(n_of, n) && runs_by(order, keys) && is_node(
            j,
            "keep"@,
            seq![("input"@, input), ("n"@, n_of), ("per"@, formal::Json::List(per))] + (if per.len()
                == 0 {
                Seq::empty()
            } else {
                seq![("missing_key"@, missing.formal())]
            }) + seq![("order"@, order)],
        )
}

/// Such a plan stops where the one that it reads does.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_keeps_rests(
    j: formal::Json,
    input: formal::Json,
    n: nat,
    per: Seq<formal::Json>,
    missing: MissingKey,
    keys: Seq<(Term, bool)>,
)
    requires
        keeps(j, input, n, per, missing, keys),
    ensures
        super::stopped::rests(j, input),
{
    let (n_of, order) = choose|n_of: formal::Json, order: formal::Json|
        #![trigger counts(n_of, n), runs_by(order, keys)]
        counts(n_of, n) && runs_by(order, keys) && is_node(
            j,
            "keep"@,
            seq![("input"@, input), ("n"@, n_of), ("per"@, formal::Json::List(per))] + (if per.len()
                == 0 {
                Seq::empty()
            } else {
                seq![("missing_key"@, missing.formal())]
            }) + seq![("order"@, order)],
        );
    let fields = seq![("input"@, input), ("n"@, n_of), ("per"@, formal::Json::List(per))] + (
    if per.len() == 0 {
        Seq::empty()
    } else {
        seq![("missing_key"@, missing.formal())]
    }) + seq![("order"@, order)];
    reveal_strlit("input");
    reveal_strlit("node");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("missing_key");
    reveal_strlit("order");
    assert("per"@.len() == 3 && "n"@.len() == 1 && "missing_key"@.len() == 11);
    assert("input"@[0] == 'i' && "node"@[0] == 'n' && "order"@[0] == 'o');
    assert("input"@.len() == 5 && "node"@.len() == 4 && "order"@.len() == 5);
    super::stopped::lemma_node_rests(j, "keep"@, input, fields);
}

/// The keys of an order that `ordered` writes, as they are read.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_reads_order(
    j: formal::Json,
    keys: Seq<(Term, bool)>,
    of: means::Choice<Seq<means::OrderKey>>,
)
    requires
        runs_by(j, keys),
        crate::made::nodes::says_order(j, of),
    ensures
        of matches means::Choice::Set(all) && all.len() == keys.len() && (forall|i: int|
            0 <= i < keys.len() ==> says_term((#[trigger] keys[i]).0.formal(), all[i].by))
            && forall|e: opentide_semantics::env::Env| #[trigger] directions(e, all) == ways(keys),
{
    let o = choose|o: crate::form::Order| #[trigger]
        o.formal() == j && o.0@.len() == keys.len() && forall|i: int|
            0 <= i < keys.len() ==> #[trigger] super::table::key_alike(o.0@[i], keys[i]);
    lemma_order(o, of);
    let all = of->Set_0;
    assert forall|i: int| 0 <= i < keys.len() implies says_term(
        (#[trigger] keys[i]).0.formal(),
        all[i].by,
    ) && all[i].dir == means::Choice::Set(
        if keys[i].1 {
            Dir::Desc
        } else {
            Dir::Asc
        },
    ) && all[i].missing == means::Choice::Set(Place::Last) by {
        assert(super::table::key_alike(o.0@[i], keys[i]));
        assert(crate::made::nodes::says_order_key(crate::made::nodes::order_key(o.0@[i]), all[i]));
        lemma_order_key(o.0@[i], all[i]);
        lemma_set(
            if keys[i].1 {
                Dir::Desc
            } else {
                Dir::Asc
            },
            all[i].dir,
        );
        lemma_set(Place::Last, all[i].missing);
    }
    assert forall|e: opentide_semantics::env::Env| #[trigger] directions(e, all) == ways(keys) by {
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] directions(e, all)[i] == ways(
            keys,
        )[i] by {
            let k = keys[i];
        }
        assert(directions(e, all) =~= ways(keys));
    }
}

/// A `keep` is read as what it says.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_reads_keep(
    j: formal::Json,
    input: formal::Json,
    n: nat,
    per: Seq<formal::Json>,
    missing: MissingKey,
    keys: Seq<(Term, bool)>,
    p: means::Plan,
)
    requires
        keeps(j, input, n, per, missing, keys),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input: q, n: count, per: by, order, ties, past } && {
            &&& says_plan(input, *q)
            &&& count == means::Choice::Set(n)
            &&& by.terms.len() == per.len()
            &&& forall|i: int| 0 <= i < per.len() ==> says_term(#[trigger] per[i], by.terms[i])
            &&& per.len() > 0 ==> by.missing == Some(means::Choice::Set(missing))
            &&& by.list == means::Choice::Set(ListKey::Whole)
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& order matches means::Choice::Set(all) && all.len() == keys.len() && (forall|i: int|
                0 <= i < keys.len() ==> says_term((#[trigger] keys[i]).0.formal(), all[i].by))
                && forall|e: opentide_semantics::env::Env| #[trigger]
                directions(e, all) == ways(keys)
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("past");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("keep");
    let (n_of, order) = choose|n_of: formal::Json, order: formal::Json|
        #![trigger counts(n_of, n), runs_by(order, keys)]
        counts(n_of, n) && runs_by(order, keys) && is_node(
            j,
            "keep"@,
            seq![("input"@, input), ("n"@, n_of), ("per"@, formal::Json::List(per))] + (if per.len()
                == 0 {
                Seq::empty()
            } else {
                seq![("missing_key"@, missing.formal())]
            }) + seq![("order"@, order)],
        );
    let of = seq![("input"@, input), ("n"@, n_of), ("per"@, formal::Json::List(per))] + (
    if per.len() == 0 {
        Seq::empty()
    } else {
        seq![("missing_key"@, missing.formal())]
    }) + seq![("order"@, order)];
    let all = seq![("node"@, formal::Json::Str("keep"@))] + of;
    if per.len() == 0 {
        assert(all =~= seq![
            ("node"@, formal::Json::Str("keep"@)),
            ("input"@, input),
            ("n"@, n_of),
            ("per"@, formal::Json::List(per)),
            ("order"@, order),
        ]);
    } else {
        assert(all =~= seq![
            ("node"@, formal::Json::Str("keep"@)),
            ("input"@, input),
            ("n"@, n_of),
            ("per"@, formal::Json::List(per)),
            ("missing_key"@, missing.formal()),
            ("order"@, order),
        ]);
        lemma_there(all, 5);
    }
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "n"@) == member(all, "n"@));
    assert(get(j, "per"@) == member(all, "per"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "past"@) == member(all, "past"@));
    assert(get(j, "ties"@) == member(all, "ties"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    lemma_keep_says(j, p);
    if per.len() > 0 {
        lemma_set(missing, p->Keep_per.missing->0);
    }
    lemma_reads_order(order, keys, p->Keep_order);
}

// ---- The first rows
/// The first `n` of some rows, or all there are.
pub(in crate::spl) open spec fn upto(rows: Seq<Record>, n: nat) -> Seq<Record> {
    rows.take(
        if n <= rows.len() {
            n as int
        } else {
            rows.len() as int
        },
    )
}

/// The first `n` rows in an order, put in any order that the keys allow, are the first of all
/// rows in one that they allow.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_first_rows(
    rows: Tuples,
    found: Seq<int>,
    n: nat,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    left: Seq<int>,
) -> (all: Seq<int>)
    requires
        is_order(found, rows.len()),
        is_sorted(rows, found, by, values),
        is_order(left, first_in(rows, found, n).len()),
        is_sorted(first_in(rows, found, n), left, by, values),
    ensures
        is_order(all, rows.len()),
        is_sorted(rows, all, by, values),
        arranged(first_in(rows, found, n), left) == upto(arranged(rows, all), n),
{
    hide(crate::told::rows::stands);
    let out = first_in(rows, found, n);
    let m = out.len();
    let after = |a: int, b: int|
        crate::told::rows::stands(
            by,
            opentide_semantics::keys::as_keys(values(rows[a].row)),
            opentide_semantics::keys::as_keys(values(rows[b].row)),
            by.len(),
        ) is After;
    let all = Seq::new(
        rows.len(),
        |i: int|
            if i < m {
                found[left[i]]
            } else {
                found[i]
            },
    );
    assert forall|i: int| 0 <= i < rows.len() implies 0 <= #[trigger] all[i] < rows.len() by {
        if i < m {
            assert(0 <= left[i] < m);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i]
        != #[trigger] all[j] by {
        if i < m {
            assert(0 <= left[i] < m);
            if j < m {
                assert(0 <= left[j] < m && left[i] != left[j]);
            }
        }
    }
    assert(is_order(all, rows.len()));
    assert forall|i: int, j: int| #![trigger all[i], all[j]] 0 <= i < j < all.len() implies !after(
        all[i],
        all[j],
    ) by {
        if j < m {
            assert(0 <= left[i] < m && 0 <= left[j] < m);
            assert(out[left[i]] == rows[found[left[i]]]);
            assert(out[left[j]] == rows[found[left[j]]]);
        } else if i < m {
            assert(0 <= left[i] < m);
            assert(!after(found[left[i]], found[j]));
        } else {
            assert(!after(found[i], found[j]));
        }
    }
    assert(is_sorted(rows, all, by, values)) by {
        assert forall|i: int, j: int| #![trigger all[i], all[j]] 0 <= i < j < all.len() implies !(
        crate::told::rows::stands(
            by,
            opentide_semantics::keys::as_keys(values(rows[all[i]].row)),
            opentide_semantics::keys::as_keys(values(rows[all[j]].row)),
            by.len(),
        ) is After) by {
            assert(!after(all[i], all[j]));
        }
    }
    assert forall|i: int| 0 <= i < m implies #[trigger] arranged(out, left)[i] == upto(
        arranged(rows, all),
        n,
    )[i] by {
        assert(0 <= left[i] < m);
    }
    assert(arranged(out, left) =~= upto(arranged(rows, all), n));
    all
}

/// The table after a `keep` of the first `n` rows, in an order of keys with these values.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_first_told(
    all: Names,
    of: Whole,
    cols: Layout,
    input: formal::Json,
    j: formal::Json,
    n: nat,
    missing: MissingKey,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order matches Running::By(keys) && keeps(j, input, n, Seq::empty(), missing, keys@),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> more(g, Flow { rows: upto(f.rows, n), cols }),
    ensures
        table_of(j, all, as_told(of, cols, order, values, more)),
{
    let keys = keys_of(order);
    let told = as_told(of, cols, order, values, may);
    let next = as_told(of, cols, order, values, more);
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, all) && #[trigger] says_plan(j, p) implies (#[trigger] gives_table(
        w,
        p,
        at,
    ) matches Ok(rows) && next(ground(w), rows)) by {
        let g = ground(w);
        lemma_reads_keep(j, input, n, Seq::empty(), missing, keys, p);
        let (q, by) = (*p->Keep_input, p->Keep_order->Set_0);
        lemma_table_of(w, input, q, at.part(0), all, told);
        let rows = gives_table(w, q, at.part(0))->Ok_0;
        let of_row = |row: Record| values(g, row);
        let good = |row: Record| is_plain_row(row);
        assert(flowing(g, of, cols, order, values, may, rows));
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
            assert(is_row(g, of, cols, rows[i].row));
        }
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < by.len() implies #[trigger] gives(
            w,
            by[k].by,
            here,
            of_row(here.row)[k],
        ) by {
            assert(worth(w, keys[k].0, here, values(g, here.row)[k]));
        }
        assert forall|row: Record| #[trigger] of_row(row).len() == by.len() by {
            assert(values(g, row).len() == keys.len());
        }
        lemma_keep_sorted_on(w, p, at, of_row, good);
        let found = choose|found: Seq<int>| #[trigger]
            is_order(found, rows.len()) && is_sorted(rows, found, directions(w.env, by), of_row)
                && gives_table(w, p, at)->Ok_0 == first_in(rows, found, n);
        let out = first_in(rows, found, n);
        assert forall|i: int| 0 <= i < out.len() implies is_row(
            g,
            of,
            cols,
            (#[trigger] out[i]).row,
        ) by {
            assert(out[i] == rows[found[i]]);
        }
        assert forall|left: Seq<int>| #[trigger] may_run(g, order, values, out, left) implies more(
            g,
            flow_in(cols, out, left),
        ) by {
            let whole = lemma_first_rows(rows, found, n, ways(keys), of_row, left);
            assert(may_run(g, order, values, rows, whole));
            let f = flow_in(cols, rows, whole);
            assert(may(g, f));
        }
    }
}

// ---- Another order
/// The table of a plan in the order of other keys: `more` holds of the rows in each order that
/// they allow, whatever order the rows had.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_reordered(
    all: Names,
    of: Whole,
    cols: Layout,
    j: formal::Json,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    then: Running,
    next: spec_fn(Ground, Record) -> Seq<Value>,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        table_of(j, all, as_told(of, cols, order, values, may)),
        then is By,
        forall|g: Ground, rows: Tuples, was: Seq<int>, found: Seq<int>|
            #![trigger may(g, flow_in(cols, rows, was)), may_run(g, then, next, rows, found)]
            (forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row))
                && is_order(was, rows.len()) && may(g, flow_in(cols, rows, was)) && may_run(
                g,
                then,
                next,
                rows,
                found,
            ) ==> more(g, flow_in(cols, rows, found)),
    ensures
        table_of(j, all, as_told(of, cols, then, next, more)),
{
    let (a, b) = (as_told(of, cols, order, values, may), as_told(of, cols, then, next, more));
    assert forall|g: Ground, rows: Tuples| #[trigger] a(g, rows) implies b(g, rows) by {
        assert(flowing(g, of, cols, order, values, may, rows));
        let was = lemma_a_flow(g, of, cols, order, values, may, rows);
        assert forall|found: Seq<int>| #[trigger] may_run(g, then, next, rows, found) implies more(
            g,
            flow_in(cols, rows, found),
        ) by {
            assert(may(g, flow_in(cols, rows, was)));
        }
    }
    lemma_table_less(j, all, a, b);
}

// ---- The first rows of each key
/// The key of a row whose key terms have these values: none where one is missing.
pub(in crate::spl) open spec fn whole_key(values: Seq<Value>) -> Option<Seq<Key>> {
    if lacks(ones(values)) {
        None
    } else {
        Some(as_keys(ones(values)))
    }
}

/// That is the key a `keep` reads that drops what lacks one and takes a list as one value.
proof fn lemma_whole_key(values: Seq<Value>)
    ensures
        keys_in(MissingKey::Drop, ListKey::Whole, values).len() <= 1,
        key_in(keys_in(MissingKey::Drop, ListKey::Whole, values)) == whole_key(values),
{
    let row = ones(values);
    let stays = |k: Seq<Value>| !lacks(k);
    lemma_whole_ways(ListKey::Whole, values);
    lemma_one_key(row);
    lemma_one_present(row, stays);
    assert(keys_in(MissingKey::Drop, ListKey::Whole, values) == seq![row].filter(stays));
    if stays(row) {
        assert(seq![row][0] == row);
    }
}

/// The rows of a table that a `keep` of the first `n` of each key leaves, in their order.
pub(in crate::spl) open spec fn first_each(
    rows: Seq<Record>,
    values: spec_fn(Record) -> Seq<Value>,
    n: nat,
) -> Seq<Record> {
    at_places(rows, |i: int| is_early(rows, |r: Record| whole_key(values(r)), n, i))
}

/// The table after a `keep` of the first `n` rows of each key, in an order of keys with these
/// values.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_first_each_told(
    all: Names,
    of: Whole,
    cols: Layout,
    input: formal::Json,
    j: formal::Json,
    n: nat,
    per: Seq<Term>,
    parts: spec_fn(Ground, Record) -> Seq<Value>,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order is By,
        keeps(j, input, n, each(per)->List_0, MissingKey::Drop, keys_of(order)),
        per.len() > 0,
        forall|g: Ground, row: Record| (#[trigger] parts(g, row)).len() == per.len(),
        forall|w: World, here: Scope, k: int|
            has_plans(w, all) && is_row(ground(w), of, cols, here.row) && 0 <= k < per.len()
                ==> #[trigger] worth(w, per[k], here, parts(ground(w), here.row)[k]),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> more(
                g,
                Flow { rows: first_each(f.rows, |row: Record| parts(g, row), n), cols },
            ),
    ensures
        table_of(j, all, as_told(of, cols, order, values, more)),
{
    let keys = keys_of(order);
    let told = as_told(of, cols, order, values, may);
    let next = as_told(of, cols, order, values, more);
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, all) && #[trigger] says_plan(j, p) implies (#[trigger] gives_table(
        w,
        p,
        at,
    ) matches Ok(rows) && next(ground(w), rows)) by {
        let g = ground(w);
        lemma_reads_keep(j, input, n, each(per)->List_0, MissingKey::Drop, keys, p);
        let (q, by, on) = (*p->Keep_input, p->Keep_order->Set_0, p->Keep_per);
        lemma_table_of(w, input, q, at.part(0), all, told);
        let rows = gives_table(w, q, at.part(0))->Ok_0;
        let of_row = |row: Record| values(g, row);
        let part = |row: Record| parts(g, row);
        let good = |row: Record| is_row(g, of, cols, row);
        assert(flowing(g, of, cols, order, values, may, rows));
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < by.len() implies #[trigger] gives(
            w,
            by[k].by,
            here,
            of_row(here.row)[k],
        ) by {
            assert(worth(w, keys[k].0, here, values(g, here.row)[k]));
        }
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < on.terms.len() implies #[trigger] gives(
            w,
            on.terms[k],
            here,
            part(here.row)[k],
        ) by {
            assert(worth(w, per[k], here, parts(g, here.row)[k]));
            assert(each(per)->List_0[k] == per[k].formal());
        }
        assert forall|row: Record| #[trigger] of_row(row).len() == by.len() by {
            assert(values(g, row).len() == keys.len());
        }
        assert forall|row: Record| #[trigger] part(row).len() == on.terms.len() by {
            assert(parts(g, row).len() == per.len());
        }
        lemma_keep_first_of_each_on(w, p, at, part, of_row, good);
        let of_key = keys_by(w.env, on, part);
        let out = gives_table(w, p, at)->Ok_0;
        assert(directions(w.env, by) == ways(keys));
        assert forall|r: Record| #[trigger]
            of_key(r).len() <= 1 && key_in(of_key(r)) == whole_key(part(r)) by {
            lemma_whole_key(part(r));
        }
        assert forall|left: Seq<int>| #[trigger] may_run(g, order, values, out, left) implies more(
            g,
            flow_in(cols, out, left),
        ) by {
            let whole = lemma_first_of_each_arranged(
                rows,
                of_key,
                ways(keys),
                of_row,
                n,
                out,
                left,
            );
            assert(may_run(g, order, values, rows, whole));
            let f = flow_in(cols, rows, whole);
            assert(may(g, f));
            let run = arranged(rows, whole);
            let (a, b) = (|r: Record| key_in(of_key(r)), |r: Record| whole_key(part(r)));
            assert(a =~= b);
            assert(arranged(out, left) == first_each(run, part, n));
        }
        assert forall|i: int| 0 <= i < out.len() implies is_row(
            g,
            of,
            cols,
            (#[trigger] out[i]).row,
        ) by {
            let left = crate::told::arranged::lemma_some_order(out, ways(keys), of_row);
            let whole = lemma_first_of_each_arranged(
                rows,
                of_key,
                ways(keys),
                of_row,
                n,
                out,
                left,
            );
            assert(rows.contains(out[i]));
            let k = choose|k: int| 0 <= k < rows.len() && rows[k] == out[i];
            assert(is_row(g, of, cols, rows[k].row));
        }
    }
}

} // verus!
