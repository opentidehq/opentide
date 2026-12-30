//! What a `keep` of the pipes gives of its input's rows: the first rows of them from the
//! earliest or from the latest, whichever order of those that tie the product picks.
//!
//! Only ghost code: a normal build has none of it.
use super::order::order_toward;
use crate::eql::Context;
use crate::eql::nodes::{held, tie_column, time_column};
use crate::form::Value as _;
use crate::made::nodes::{is_node, lemma_count, lemma_keep_says, says_order};
use crate::made::{lemma_absent, lemma_there, says_plan};
use crate::told::first_in;
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_tells, within};
use crate::told::{gives, lemma_plain_gives};
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Scope, Stop, Table, is_order};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value};
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The way each part of the order of a `keep` goes: the earliest first and what has no value
/// before the rest, or the reverse.
pub(in crate::eql) open(in crate::eql) spec fn toward_ways(
    context: Context<'_>,
    latest: bool,
) -> Seq<(Dir, Place)> {
    let way = if latest {
        (Dir::Desc, Place::Last)
    } else {
        (Dir::Asc, Place::First)
    };
    match tie_column(context) {
        Some(_) => seq![way, way],
        None => seq![way],
    }
}

/// What a row holds under each part of that order: its time, then its tiebreaker.
pub(in crate::eql) open(in crate::eql) spec fn toward_values(context: Context<'_>) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record|
        match tie_column(context) {
            Some(tie) => seq![held(row, time_column(context)), held(row, tie)],
            None => seq![held(row, time_column(context))],
        }
}

/// Whether a table is the first `n` of some rows from an end: in an order that the way says,
/// of one of those that tie, or none where there are none.
pub(in crate::eql) open(in crate::eql) spec fn is_kept_toward(
    rows: Table,
    out: Table,
    context: Context<'_>,
    latest: bool,
    n: nat,
) -> bool {
    exists|found: Seq<int>| #[trigger]
        is_order(found, rows.len()) && is_sorted(
            rows,
            found,
            toward_ways(context, latest),
            toward_values(context),
        ) && out == first_in(rows, found, n)
}

/// Whether a plan is a `keep` of the first `count` rows of a plan, from an end, and what it
/// gives of the rows that plan gives.
pub(in crate::eql) open(in crate::eql) spec fn keeps_toward(
    input: formal::Json,
    j: formal::Json,
    context: Context<'_>,
    latest: bool,
    count: u32,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Keep { input: q, .. } && says_plan(input, *q)
            && forall|w: World, at: Scope|
            admits(w.module, w.env) ==> #[trigger] gives_toward(
                w,
                *q,
                p,
                at,
                context,
                latest,
                count,
            ))
}

/// What a `keep` gives in a world and a scope: its input's stop, or the first rows of the
/// rows of its input from an end.
pub(in crate::eql) open(in crate::eql) spec fn gives_toward(
    w: World,
    input: means::Plan,
    p: means::Plan,
    at: Scope,
    context: Context<'_>,
    latest: bool,
    count: u32,
) -> bool {
    match table(w, input, at.part(0)) {
        Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
        Ok(rows) => table(w, p, at) matches Ok(out) && is_kept_toward(
            rows,
            out,
            context,
            latest,
            count as nat,
        ),
    }
}

/// How a `keep` of some rows in an order is read.
proof fn lemma_reads_keep(
    j: formal::Json,
    input: formal::Json,
    order: formal::Json,
    count: u32,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, count.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n, per, order: by, ties, past } && says_plan(
            input,
            *q,
        ) && n == means::Choice::Set(count as nat) && per.terms.len() == 0 && says_order(order, by)
            && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ),
{
    letters!["node" "input" "n" "per" "order" "past" "ties" "keep"];
    let of = seq![
        ("input"@, input),
        ("n"@, count.formal()),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order),
    ];
    let all = seq![("node"@, formal::Json::Str("keep"@))] + of;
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
    lemma_keep_says(j, p);
    lemma_count(count, p->Keep_n);
}

/// A `keep` written with the order of `order_toward` keeps the first rows from an end.
pub(in crate::eql) proof fn lemma_keeps_toward(
    j: formal::Json,
    input: formal::Json,
    order: formal::Json,
    count: u32,
    context: Context<'_>,
    latest: bool,
)
    requires
        forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
            says_order(order, o) ==> o == means::Choice::Set(order_toward(context, latest)),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, count.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order),
            ],
        ),
    ensures
        keeps_toward(input, j, context, latest, count),
{
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (p matches means::Plan::Keep {
        input: q,
        ..
    } && says_plan(input, *q) && forall|w: World, at: Scope|
        admits(w.module, w.env) ==> #[trigger] gives_toward(
            w,
            *q,
            p,
            at,
            context,
            latest,
            count,
        )) by {
        lemma_reads_keep(j, input, order, count, p);
        let keys = order_toward(context, latest);
        assert(p->Keep_order == means::Choice::Set(keys));
        assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] gives_toward(
            w,
            *p->Keep_input,
            p,
            at,
            context,
            latest,
            count,
        ) by {
            let values = toward_values(context);
            assert forall|here: Scope, k: int|
                within(here, at) && 0 <= k < keys.len() implies #[trigger] gives(
                w,
                keys[k].by,
                here,
                values(here.row)[k],
            ) by {
                lemma_plain_gives(w, keys[k].by, here, values(here.row)[k]);
            }
            assert forall|row: Record| #[trigger] values(row).len() == keys.len() by {}
            lemma_keep_sorted_tells(w, p, at, values);
            assert(directions(w.env, keys) =~= toward_ways(context, latest));
        }
    }
}

} // verus!
