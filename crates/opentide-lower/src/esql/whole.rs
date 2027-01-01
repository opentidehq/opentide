//! A whole query: its commands, and the `LIMIT` that ends every query.
//!
//! Verus: proved in #5242
//!
//! [`Lower::whole`] goes over the commands (`steps`) and puts the last cut behind them
//! ([`Lower::cut`]). Its contract is one theorem from the plain tree of a query to its rows
//! ([`answers`]): for a query of the commands that are proved, the plan gives the first rows
//! of what `stages` says of the commands one after the other, in an order that the last
//! `SORT` allows, and as many as the rule or the engine cuts at ([`last_cut`]).
//!
//! The cut is left out where there can be no more rows, so the theorem needs how many a
//! query has at most ([`most_by`]): [`lemma_most`] counts them through each command.
//!
//! What is not in it is what [`lower`](super::lower) does after: the columns that the result
//! shows under the query's own names, the boxes of `SET`, the bound of `integer` numbers and
//! [`Session::finish_boxing`](crate::session::Session::finish_boxing), which is proved of
//! itself.

use opentide_esql::reading::Query;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Does, Expr, Field, Pipeline, Stats, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::Group;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::Context;
#[cfg(verus_keep_ghost)]
use super::asked_proof::{other_step, sample_step, sets_columns};
#[cfg(verus_keep_ghost)]
use super::chained_proof::{lemma_some_order, stood};
#[cfg(verus_keep_ghost)]
use super::columns::stages_clauses;
#[cfg(verus_keep_ghost)]
use super::columns_proof::{project_step, standing, tidy};
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::chained;
use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, whole_literal};
#[cfg(verus_keep_ghost)]
use super::limited_proof::limit_by_step;
#[cfg(verus_keep_ghost)]
use super::renamed_proof::rename_step;
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted::{is_limit, last_cut};
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, at_most_rows, first_step, lemma_limit_number, turned};
#[cfg(verus_keep_ghost)]
use super::sorts_proof::mixed_step;
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, then, where_step};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, Told, limited_by, picks, renamed_by};
#[cfg(verus_keep_ghost)]
use super::stats_proof::stats_step;
#[cfg(verus_keep_ghost)]
use super::steps::{
    Been, Way, all_ready, begins, first_most, has_been, is_after, is_begun, is_for, is_neat,
    is_sayable, is_sayable_after, is_steady, led, led_after, led_by, most_after, most_by,
    one_ready, source_of, starts, stirred,
};
#[cfg(verus_keep_ghost)]
use super::turned_proof::sort_step;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

verus! {

// How many rows a command gives -----------------------------------------------------------
/// No more of some rows are left than there are, each at a place of its own.
proof fn lemma_picked(before: Table, after: Table, places: Seq<int>)
    requires
        picks(before, after, places),
    ensures
        after.len() <= before.len(),
{
    places.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, before.len() as int);
    vstd::set_lib::lemma_int_range(0, before.len() as int);
    assert(places.to_set().subset_of(all));
    vstd::set_lib::lemma_len_subset(places.to_set(), all);
}

/// Nor by a `LIMIT n BY`.
proof fn lemma_limited_by(rows: Table, of: spec_fn(Record) -> Seq<Value>, n: int)
    ensures
        limited_by(rows, of, n).len() <= rows.len(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_limited_by(rows.drop_last(), of, n);
    }
}

/// `RENAME` gives a row for each.
proof fn lemma_renamed(clauses: Seq<(Text, Text)>, of: Flow)
    ensures
        renamed_by(clauses, of).rows.len() == of.rows.len(),
    decreases clauses.len(),
{
    if clauses.len() > 0 {
        lemma_renamed(clauses.drop_last(), of);
    }
}

/// The fields of an `EVAL` give a row for each.
proof fn lemma_fields_most(
    may: spec_fn(Flow) -> bool,
    t: Told,
    fields: Seq<Field>,
    flags: Seq<bool>,
    n: nat,
    m: nat,
)
    requires
        at_most_rows(may, m),
    ensures
        at_most_rows(chained(may, t, fields, flags, n), m),
        at_most_rows(stood(may, t, fields, flags, n), m),
    decreases n,
{
    if !(n == 0 || n > fields.len() || n > flags.len()) {
        lemma_fields_most(may, t, fields, flags, (n - 1) as nat, m);
    }
}

/// Rows whose every order is of at most so many are no more than that.
proof fn lemma_turned_most(turns: Turns, may: spec_fn(Flow) -> bool, m: nat)
    requires
        at_most_rows(may, m),
    ensures
        at_most_rows(turned(turns, may), m),
{
    assert forall|f: Flow| #[trigger] turned(turns, may)(f) implies f.rows.len() <= m by {
        let found = lemma_some_order(turns, f.rows);
        let there = Flow { rows: super::sorted_proof::in_turn(f.rows, found), ..f };
        assert(may(there));
        assert(there.rows.len() == f.rows.len());
    }
}

/// A `LIMIT` leaves no more than it says.
proof fn lemma_limit_most(l: Lower<'_>, may: spec_fn(Flow) -> bool, t: Told, count: Expr, m: nat)
    requires
        is_limit(l, count, Seq::empty()),
        m >= whole_literal(count)->0 || at_most_rows(may, m),
    ensures
        at_most_rows(then(may, super::sorted_proof::limit_step(t, count)), m),
{
    let n = whole_literal(count)->0;
    let after = then(may, super::sorted_proof::limit_step(t, count));
    assert forall|f: Flow| #[trigger] after(f) implies f.rows.len() <= m by {
        let before = choose|before: Flow| #[trigger]
            may(before) && super::sorted_proof::limit_step(t, count)(before, f);
        lemma_limit_number(t, before.cols, count, n);
    }
}

/// Whether a command gives no more rows than it is given.
spec fn no_more(step: spec_fn(Flow, Flow) -> bool) -> bool {
    forall|before: Flow, after: Flow| #[trigger]
        step(before, after) ==> after.rows.len() <= before.rows.len()
}

/// Such a command leaves at most as many.
proof fn lemma_then_most(may: spec_fn(Flow) -> bool, step: spec_fn(Flow, Flow) -> bool, m: nat)
    requires
        at_most_rows(may, m),
        no_more(step),
    ensures
        at_most_rows(then(may, step), m),
{
}

/// So does one up to how a column is stored.
proof fn lemma_standing_most(step: spec_fn(Flow, Flow) -> bool)
    requires
        no_more(step),
    ensures
        no_more(standing(step)),
{
}

/// The same rows in any order are as many.
proof fn lemma_stirred_most()
    ensures
        no_more(stirred()),
{
}

/// `WHERE` gives no row more.
proof fn lemma_where_most(t: Told, cond: Expr)
    ensures
        no_more(where_step(t, cond)),
{
    assert forall|before: Flow, after: Flow| #[trigger]
        where_step(t, cond)(before, after) implies after.rows.len() <= before.rows.len() by {
        before.rows.lemma_filter_len(
            |r: Tuple| super::meaning::kept(super::stages::asked(t, before.cols, r.row), cond),
        );
    }
}

/// `STATS` without a `BY` gives one row.
proof fn lemma_stats_most(may: spec_fn(Flow) -> bool, t: Told, of: Stats)
    requires
        of.by@.len() == 0,
    ensures
        at_most_rows(then(may, stats_step(t, of)), 1),
{
    let after = then(may, stats_step(t, of));
    assert forall|f: Flow| #[trigger] after(f) implies f.rows.len() <= 1 by {
        let before = choose|before: Flow| #[trigger] may(before) && stats_step(t, of)(before, f);
        let bare = choose|bare: Flow| #[trigger]
            super::stages::stats_command(t, of.by@, of.gives@, before, bare) && f.cols == bare.cols
                && f.series == bare.series && super::stats_proof::alike_rows(
                f.rows,
                bare.rows,
                super::stages::titles(t, of.by@),
            );
        let groups = choose|groups: Seq<Group>| #[trigger]
            super::stages::stats_groups(t, before.cols, before.rows, of.by@, of.gives@, groups)
                && bare.rows.len() == groups.len();
        assert(groups.len() == 1);
    }
}

/// A command whose input nothing says is tidy.
#[verifier::spinoff_prover]
proof fn lemma_most_after(
    l: Lower<'_>,
    turns: Turns,
    may: spec_fn(Flow) -> bool,
    t: Told,
    step: Step,
    way: Way,
    most: Option<u32>,
)
    requires
        is_sayable_after(l, step.does),
        most matches Some(m) ==> at_most_rows(may, m as nat),
        step.does matches Does::Stats(of) ==> super::stats_named::kept_so(t.text, of, way.kept),
    ensures
        most_after(most, step.does) matches Some(m) ==> at_most_rows(
            led_after(turns, may, t, step, way),
            m as nat,
        ),
{
    hide(at_most_rows);
    hide(stats_step);
    hide(where_step);
    hide(no_more);
    hide(stirred);
    hide(turned);
    if let Some(m) = most_after(most, step.does) {
        let had = turned(turns, may);
        lemma_stirred_most();
        match step.does {
            Does::Where(c) => {
                lemma_turned_most(turns, may, m as nat);
                lemma_where_most(t, c);
                lemma_then_most(had, where_step(t, c), m as nat);
                lemma_then_most(then(had, where_step(t, c)), stirred(), m as nat);
            },
            Does::Eval(of) => {
                let n = of@.len();
                lemma_turned_most(turns, may, m as nat);
                lemma_fields_most(had, t, of@, way.flags, n, m as nat);
                lemma_then_most(chained(had, t, of@, way.flags, n), stirred(), m as nat);
            },
            Does::Stats(of) => {
                assert(of.by@.len() == 0);
                assert(way.kept.by@ == super::stages::last_named(t, of.by@)) by {
                    reveal(super::stats_named::kept_so);
                }
                lemma_stats_most(had, t, way.kept);
                lemma_then_most(then(had, stats_step(t, way.kept)), stirred(), 1);
            },
            Does::Limit(c, keys) => {
                assert(keys@ =~= Seq::empty());
                if let Some(least) = most {
                    if m == least {
                        lemma_limit_most(l, may, t, c, m as nat);
                    } else {
                        lemma_limit_most(l, may, t, c, m as nat);
                    }
                } else {
                    lemma_limit_most(l, may, t, c, m as nat);
                }
            },
            _ => {},
        }
    }
}

/// One that is given tidy rows.
#[verifier::spinoff_prover]
proof fn lemma_most_led(
    l: Lower<'_>,
    may: spec_fn(Flow) -> bool,
    t: Told,
    step: Step,
    way: Way,
    most: Option<u32>,
)
    requires
        is_sayable(l, step.does),
        most matches Some(m) ==> at_most_rows(may, m as nat),
    ensures
        most_after(most, step.does) matches Some(m) ==> at_most_rows(
            led(may, t, step, way),
            m as nat,
        ),
{
    hide(at_most_rows);
    hide(where_step);
    hide(no_more);
    if let Some(m) = most_after(most, step.does) {
        let m = m as nat;
        match step.does {
            Does::Where(c) => {
                lemma_where_most(t, c);
                lemma_then_most(may, where_step(t, c), m);
            },
            Does::Eval(of) => lemma_fields_most(may, t, of@, way.flags, of@.len(), m),
            Does::Keep(of) => {
                assert(no_more(project_step(of@, true))) by {
                    reveal(no_more);
                }
                lemma_standing_most(project_step(of@, true));
                lemma_then_most(may, standing(project_step(of@, true)), m);
            },
            Does::Drop(of) => {
                assert(no_more(project_step(of@, false))) by {
                    reveal(no_more);
                }
                lemma_standing_most(project_step(of@, false));
                lemma_then_most(may, standing(project_step(of@, false)), m);
            },
            Does::Rename(of) => {
                let clauses = stages_clauses(of@);
                assert(no_more(rename_step(clauses))) by {
                    reveal(no_more);
                    assert forall|before: Flow, after: Flow| #[trigger]
                        rename_step(clauses)(before, after) implies after.rows.len()
                        <= before.rows.len() by {
                        lemma_renamed(clauses, before);
                    }
                }
                lemma_standing_most(rename_step(clauses));
                lemma_then_most(may, standing(rename_step(clauses)), m);
            },
            Does::Sort(keys) => {
                assert(no_more(mixed_step()) && no_more(sort_step(t, keys@))) by {
                    reveal(no_more);
                }
                lemma_then_most(may, mixed_step(), m);
                lemma_then_most(may, sort_step(t, keys@), m);
            },
            Does::Limit(c, keys) => {
                if keys@.len() == 0 {
                    assert(keys@ =~= Seq::empty());
                    lemma_limit_most(l, may, t, c, m);
                } else {
                    let step = limit_by_step(t, c, keys@);
                    assert(no_more(step)) by {
                        reveal(no_more);
                        assert forall|before: Flow, after: Flow| #[trigger]
                            step(before, after) implies after.rows.len() <= before.rows.len() by {
                            lemma_limit_by_most(t, c, keys@, before, after);
                        }
                    }
                    lemma_then_most(may, step, m);
                }
            },
            Does::Other(o) => {
                if sets_columns(o) {
                    assert(no_more(other_step(t, step.at, o))) by {
                        reveal(no_more);
                    }
                    lemma_standing_most(other_step(t, step.at, o));
                    lemma_then_most(may, standing(other_step(t, step.at, o)), m);
                } else {
                    assert(no_more(sample_step())) by {
                        reveal(no_more);
                        assert forall|before: Flow, after: Flow| #[trigger]
                            sample_step()(before, after) implies after.rows.len()
                            <= before.rows.len() by {
                            let places = choose|places: Seq<int>| #[trigger]
                                picks(before.rows, after.rows, places);
                            lemma_picked(before.rows, after.rows, places);
                        }
                    }
                    lemma_then_most(may, sample_step(), m);
                }
            },
            _ => {},
        }
    }
}

/// `LIMIT n BY` gives no row more.
proof fn lemma_limit_by_most(t: Told, count: Expr, by: Seq<Expr>, before: Flow, after: Flow)
    requires
        super::stages::limit_command(t, count, by, before, after),
        by.len() > 0,
    ensures
        after.rows.len() <= before.rows.len(),
{
    if let Some(n) = super::stages::row_limit(t, before.cols, count) {
        lemma_limited_by(
            before.rows,
            |r: Record|
                by.map_values(
                    |e: Expr|
                        opentide_semantics::value::one(super::stages::on(t, before.cols, r, e)),
                ),
            n,
        );
    }
}

/// The first `n` commands give no more rows than the lowering counts.
proof fn lemma_most(first: Lower<'_>, of: Pipeline, been: Seq<Been<'_>>, t: Told, n: nat, k: nat)
    requires
        1 <= k <= n,
        all_ready(t, of.steps@, been, n),
        is_for(t, first, of, been),
        forall|i: nat| 1 <= i < n ==> #[trigger] has_been(first, first_most(None, of), of, been, i),
    ensures
        most_by(first_most(None, of), of.steps@, k) matches Some(m) ==> at_most_rows(
            led_by(begins(t, of, been), t, of.steps@, been, k),
            m as nat,
        ),
    decreases k,
{
    let steps = of.steps@;
    let most = first_most(None, of);
    let start = begins(t, of, been);
    if k <= 1 {
        if let Does::Row(fields) = steps[0].does {
            let flags = been[0].way.flags;
            let one = super::sources_proof::row_start();
            assert(at_most_rows(one, 1));
            lemma_fields_most(one, t, fields@, flags, fields@.len(), 1);
        }
    } else {
        let i = (k - 1) as nat;
        lemma_most(first, of, been, t, n, i);
        assert(has_been(first, most, of, been, i));
        assert(all_ready(t, steps, been, i + 1));
        let now = been[i as int];
        assert(one_ready(t, steps, now, i as int));
        let had = led_by(start, t, steps, been, i);
        if is_after(steps, i as int) {
            lemma_most_after(
                now.l,
                now.turns,
                had,
                t,
                steps[i as int],
                now.way,
                most_by(most, steps, i),
            );
        } else {
            lemma_most_led(now.l, had, t, steps[i as int], now.way, most_by(most, steps, i));
        }
    }
}

// The query ---------------------------------------------------------------------------------
/// Whether the order of a query's rows is that of its `SORT`s, or none. The rows of a `TS` in a
/// query without a `SORT` or `STATS` come newest first to the first cut
/// ([`sorted_before`](super::stages::sorted_before), `ended`), which the lowering does not say:
/// its plan allows any of the rows. The theorem leaves such a query out.
pub(super) open spec fn is_ordered(of: Pipeline) -> bool {
    super::stages::reads_series(of) ==> super::stages::orders_in(of, of.steps@.len())
}

/// The cut is the one that [`ended`](super::stages::ended) makes, but for a `TS` with a
/// `STATS`, of which the engine gives more rows; no such `STATS` is in the theorem.
proof fn lemma_cut_meant(of: Query, context: Context)
    requires
        !super::stages::series_stats(of.main.steps@),
    ensures
        ({
            let most = super::stages::most_rows(
                super::stages::series_stats(of.main.steps@),
                of.is_limited || context.limit is Some,
            );
            last_cut(context, of.is_limited) as int == match context.limit {
                Some(n) => if n < most {
                    n as int
                } else {
                    most
                },
                None => most,
            }
        }),
{
}

/// Whether a plan answers a query: it gives what comes of the commands one after the other,
/// cut at the last, in an order that `turns` allows. `been` is how the lowering came to it
/// ([`has_been`]): what [`all_ready`] asks is asked of plans that give what the commands
/// before say.
pub(super) open spec fn answers(
    first: Lower<'_>,
    of: Pipeline,
    cut: int,
    been: Seq<Been<'_>>,
    turns: Turns,
    now: Lower<'_>,
    r: Json,
) -> bool {
    let n = of.steps@.len();
    &&& been.len() == n
    &&& forall|i: nat| 1 <= i < n ==> #[trigger] has_been(first, first_most(None, of), of, been, i)
    &&& forall|t: Told| #[trigger]
        all_ready(t, of.steps@, been, n) && is_for(t, first, of, been) ==> {
            let h = How { t, named: now.s.named() };
            let neat = is_neat(of.steps@, n as int);
            &&& is_steady(now, turns)
            &&& gives(
                r,
                h,
                cols_of(now.env),
                source_of(of).is_series && neat,
                turned(
                    turns,
                    then(led_by(begins(t, of, been), t, of.steps@, been, n), first_step(cut)),
                ),
            )
            &&& neat ==> tidy(r, h, cols_of(now.env))
        }
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// The commands of a query and the cut that ends it.
    #[verus_spec(r =>
        ensures
            is_begun(*old(self), query.main) && is_ordered(query.main)
                ==> exists|been: Seq<Been<'_>>, turns: Turns| #[trigger] answers(
                    *old(self), query.main, last_cut(context, query.is_limited) as int, been, turns,
                    *final(self), r.formal(),
                ),
    )]
    pub(super) fn whole(&mut self, query: &Query, context: Context) -> Plan {
        let mut pipe = Pipe {
            order: Vec::new(),
            most: None,
        };
        proof_decl! {
            let ghost first = *self;
            let ghost begun = pipe;
        }
        let main = self.pipeline(&query.main, None, &mut pipe);
        proof_decl! {
            let ghost mid = *self;
            let ghost made = main.formal();
            let ghost had = pipe;
        }
        let r = self.cut(main, query, &mut pipe, context);
        proof! {
            if is_begun(first, query.main) && is_ordered(query.main) {
                assert(starts(first, begun, query.main));
                let of = query.main;
                let n = of.steps@.len();
                let cut = last_cut(context, query.is_limited) as int;
                let been = choose|been: Seq<Been<'_>>| #[trigger] super::steps::leads_by(
                    first, first_most(None, of), of, been, n, mid, had, made,
                );
                assert forall|t: Told| #[trigger]
                    all_ready(t, of.steps@, been, n) && is_for(t, first, of, been) implies {
                    let h = How { t, named: self.s.named() };
                    let neat = is_neat(of.steps@, n as int);
                    &&& is_steady(*self, had.turns())
                    &&& gives(
                        r.formal(), h, cols_of(self.env), source_of(of).is_series && neat,
                        turned(had.turns(), then(led_by(begins(t, of, been), t, of.steps@, been, n), first_step(cut))),
                    )
                    &&& neat ==> tidy(r.formal(), h, cols_of(self.env))
                } by {
                    lemma_most(first, of, been, t, n, n);
                    let h = How { t, named: mid.s.named() };
                    let more = How { t, named: self.s.named() };
                    let neat = is_neat(of.steps@, n as int);
                    let may = led_by(begins(t, of, been), t, of.steps@, been, n);
                    assert(gives(made, h, cols_of(mid.env), source_of(of).is_series && neat, turned(had.turns(), may)));
                    super::steps::lemma_kept_more(
                        r.formal(), h, more, cols_of(mid.env), source_of(of).is_series && neat,
                        turned(had.turns(), then(may, first_step(cut))), neat,
                    );
                }
                assert(answers(first, of, cut, been, had.turns(), *self, r.formal()));
            }
        }
        r
    }
}
