//! `condition`: the rows that its filters leave are those for which every line holds, as the
//! pages say of a group (`meaning::stages::conditions::condition_met`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs::{lemma_filter_all, lemma_filter_has};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Line, Part, Says};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::columns::none_optional;
#[cfg(verus_keep_ghost)]
use super::expr::{covered_truth, gives_truth, lemma_same_test_ready, test_ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, input_of, lemma_fits_fewer, lemma_same_input, proved_in};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::conditions::condition_met;
#[cfg(verus_keep_ghost)]
use super::meaning::{exists_named, holds};
#[cfg(verus_keep_ghost)]
use super::shape::APART;
#[cfg(verus_keep_ghost)]
use super::sifted::{sieves, sifts};
#[cfg(verus_keep_ghost)]
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{kept, lemma_all_tells, lemma_kept_twice, tells, true_when};

verus! {

// ---- The lines
/// Whether each line of a condition is one whose test is proved.
pub(super) open spec fn lines_covered(lines: Seq<Line>) -> bool {
    forall|i: int|
        0 <= i < lines.len() ==> ((#[trigger] lines[i]).says matches Says::Part(part)
            ==> covered_truth(part, 0))
}

/// What a condition reads: the columns of a group, or those of a row.
pub(super) open spec fn ctx_above(grouped: bool) -> Ctx {
    if grouped {
        Ctx::Grouped
    } else {
        Ctx::Above
    }
}

/// Whether each line can be asked of a row: what it reads is there, and every event that the
/// condition cannot hold without is.
pub(super) open spec fn lines_ready(l: Lowering, ctx: Ctx, q: Asked, lines: Seq<Line>) -> bool {
    &&& forall|i: int|
        0 <= i < lines.len() ==> ((#[trigger] lines[i]).says matches Says::Part(part)
            ==> test_ready(l, ctx, q, part, 0))
    &&& forall|name: Seq<char>|
        (#[trigger] input_of(l, name)) matches Some(i) && none_optional(l, i) ==> exists_named(
            q,
            name,
        )
}

/// Whether a part is `$e` of an event that every row has.
pub(super) open spec fn is_event_there(l: Lowering, part: Part) -> bool {
    part.is matches Kind::Variable(name) && input_of(l, name@) matches Some(i) && none_optional(
        l,
        i,
    )
}

/// Whether a line says no more than that such events are there.
pub(super) open spec fn says_there(l: Lowering, part: Part) -> bool {
    match part.is {
        Kind::And(of) => forall|i: int| 0 <= i < of@.len() ==> is_event_there(l, #[trigger] of@[i]),
        _ => is_event_there(l, part),
    }
}

/// Whether some parts hold of a row.
pub(super) open spec fn all_hold(q: Asked, of: Seq<Part>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> holds(q, #[trigger] of[k], 0)
}

/// Whether some filters test these parts, which hold together exactly where the lines do.
pub(super) open spec fn are_conditions(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    lines: Seq<Line>,
) -> bool {
    &&& of.len() == filters.len()
    &&& forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger true_when(w, filters[k].0, s, holds(q, of[k], 0))]
        0 <= k < of.len() && fits(l, ctx, q, w, s) && lines_ready(first, ctx, q, lines)
            ==> true_when(w, filters[k].0, s, holds(q, of[k], 0))
    &&& forall|q: Asked| #[trigger]
        lines_ready(first, ctx, q, lines) ==> condition_met(q, lines) == all_hold(q, of)
}

/// What is ready of some lines is of the first of them, and they are met where those are and
/// the last holds.
proof fn lemma_but_last(l: Lowering, ctx: Ctx, q: Asked, lines: Seq<Line>, i: int)
    requires
        0 <= i < lines.len(),
    ensures
        lines_ready(l, ctx, q, lines.take(i + 1)) ==> lines_ready(l, ctx, q, lines.take(i)),
        condition_met(q, lines.take(i + 1)) == (condition_met(q, lines.take(i))
            && match lines[i].says {
            Says::Part(part) => holds(q, part, 0),
            _ => true,
        }),
{
    let (now, before) = (lines.take(i + 1), lines.take(i));
    assert(forall|k: int| 0 <= k < i ==> now[k] == before[k]);
    assert(now[i] == lines[i]);
}

/// An event that every row has is one in every lowering that has grown.
proof fn lemma_inputs_there(was: Lowering, is: Lowering)
    requires
        grows(was, is),
    ensures
        forall|name: Seq<char>| #[trigger] input_of(is, name) == input_of(was, name),
{
    assert forall|name: Seq<char>| #[trigger] input_of(is, name) == input_of(was, name) by {
        lemma_same_input(was.inputs@, is.inputs@, name, 0);
    }
}

/// Filters go on testing their parts in a lowering that has grown.
proof fn lemma_conditions_on(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    lines: Seq<Line>,
)
    requires
        grows(was, is),
        are_conditions(first, was, ctx, filters, of, lines),
    ensures
        are_conditions(first, is, ctx, filters, of, lines),
{
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger true_when(w, filters[k].0, s, holds(q, of[k], 0))]
        0 <= k < of.len() && fits(is, ctx, q, w, s) && lines_ready(
            first,
            ctx,
            q,
            lines,
        ) implies true_when(w, filters[k].0, s, holds(q, of[k], 0)) by {
        lemma_fits_fewer(was, is, ctx, q, w, s);
    }
}

/// A line that tests nothing, or only that events are there that every row has, needs no
/// filter.
pub(super) proof fn lemma_line_left(
    first: Lowering,
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    lines: Seq<Line>,
    i: int,
)
    requires
        0 <= i < lines.len(),
        grows(first, was),
        grows(was, is),
        proved_in(was),
        are_conditions(first, was, ctx, filters, of, lines.take(i)),
        lines[i].says matches Says::Part(part) ==> says_there(was, part),
    ensures
        grows(first, is),
        proved_in(is),
        are_conditions(first, is, ctx, filters, of, lines.take(i + 1)),
{
    lemma_grows_on(first, was, is);
    lemma_conditions_on(first, was, is, ctx, filters, of, lines.take(i));
    let now = lines.take(i + 1);
    assert forall|q: Asked| #[trigger] lines_ready(first, ctx, q, now) implies condition_met(q, now)
        == all_hold(q, of) by {
        lemma_but_last(first, ctx, q, lines, i);
        if let Says::Part(part) = lines[i].says {
            lemma_inputs_there(first, was);
            assert forall|p: Part| is_event_there(was, p) implies #[trigger] holds(q, p, 0)
                && holds(q, p, 1) by {
                if let Kind::Variable(name) = p.is {
                    assert(input_of(first, name@) == input_of(was, name@));
                    assert(exists_named(q, name@));
                }
            }
            match part.is {
                Kind::And(parts) => {
                    assert forall|k: int| 0 <= k < parts@.len() implies holds(
                        q,
                        #[trigger] parts@[k],
                        1,
                    ) by {
                        assert(is_event_there(was, parts@[k]));
                        assert(holds(q, parts@[k], 0));
                    }
                },
                _ => {
                    assert(is_event_there(was, part));
                },
            }
            assert(holds(q, part, 0));
        }
    }
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger true_when(w, filters[k].0, s, holds(q, of[k], 0))]
        0 <= k < of.len() && fits(is, ctx, q, w, s) && lines_ready(
            first,
            ctx,
            q,
            now,
        ) implies true_when(w, filters[k].0, s, holds(q, of[k], 0)) by {
        lemma_but_last(first, ctx, q, lines, i);
    }
}

/// A line that is tested has a filter that tells whether it holds.
pub(super) proof fn lemma_line_tested(
    first: Lowering,
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    ctx: Ctx,
    before: Seq<(Predicate, ByteSpan)>,
    after: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    lines: Seq<Line>,
    i: int,
    part: Part,
    made: Predicate,
)
    requires
        0 <= i < lines.len(),
        grows(first, was),
        grows(was, mid),
        proved_in(mid),
        are_conditions(first, was, ctx, before, of, lines.take(i)),
        lines[i].says == Says::Part(part),
        gives_truth(mid, is, made, part, ctx, 0),
        after.len() == before.len() + 1,
        after.drop_last() == before,
        after.last().0 == made,
    ensures
        grows(first, is),
        proved_in(is),
        are_conditions(first, is, ctx, after, of.push(part), lines.take(i + 1)),
{
    lemma_grows_on(first, was, mid);
    lemma_grows_on(first, mid, is);
    lemma_grows_on(was, mid, is);
    lemma_conditions_on(first, was, is, ctx, before, of, lines.take(i));
    let (now, all) = (lines.take(i + 1), of.push(part));
    assert(now[i] == lines[i]);
    assert forall|k: int, q: Asked, w: World, s: Scope|
        #![trigger true_when(w, after[k].0, s, holds(q, all[k], 0))]
        0 <= k < all.len() && fits(is, ctx, q, w, s) && lines_ready(
            first,
            ctx,
            q,
            now,
        ) implies true_when(w, after[k].0, s, holds(q, all[k], 0)) by {
        lemma_but_last(first, ctx, q, lines, i);
        if k < of.len() {
            assert(after[k] == before[k] && all[k] == of[k]);
            assert(true_when(w, before[k].0, s, holds(q, of[k], 0)));
        } else {
            lemma_same_test_ready(first, mid, ctx, q, part, 0);
        }
    }
    assert forall|q: Asked| #[trigger] lines_ready(first, ctx, q, now) implies condition_met(q, now)
        == all_hold(q, all) by {
        lemma_but_last(first, ctx, q, lines, i);
        assert(all_hold(q, all) == (all_hold(q, of) && holds(q, part, 0))) by {
            assert(all[of.len() as int] == part);
            assert(forall|k: int| 0 <= k < of.len() ==> all[k] == of[k]);
        }
    }
}

// ---- The filters
/// The predicates of some filters.
pub(super) open spec fn tests_of(filters: Seq<(Predicate, ByteSpan)>) -> Seq<Predicate> {
    filters.map_values(|one: (Predicate, ByteSpan)| one.0)
}

/// Whether a plan is another with these filters over it, one node for each.
pub(super) open spec fn is_filtered(
    from: formal::Json,
    filters: Seq<(Predicate, ByteSpan)>,
    p: means::Plan,
) -> bool
    decreases filters.len(),
{
    if filters.len() == 0 {
        says_plan(from, p)
    } else {
        p matches means::Plan::Filter { input, condition } && says(
            filters.last().0.formal(),
            condition,
        ) && is_filtered(from, filters.drop_last(), *input)
    }
}

/// The same where many filters are one of them all.
pub(super) open spec fn is_sifted(
    from: formal::Json,
    filters: Seq<(Predicate, ByteSpan)>,
    p: means::Plan,
) -> bool {
    if filters.len() > APART {
        p matches means::Plan::Filter { input, condition } && says_plan(from, *input) && (
        condition matches means::Predicate::All(ps) && each_says(tests_of(filters), ps))
    } else {
        is_filtered(from, filters, p)
    }
}

/// A plan with a node for each of some filters over another is read as such.
pub(super) proof fn lemma_sifts_filtered(
    j: formal::Json,
    from: formal::Json,
    filters: Seq<(Predicate, ByteSpan)>,
    p: means::Plan,
)
    requires
        sifts(j, from, tests_of(filters)),
        says_plan(j, p),
    ensures
        is_filtered(from, filters, p),
    decreases filters.len(),
{
    let tests = tests_of(filters);
    if filters.len() > 0 {
        let m = choose|m: formal::Json| #[trigger]
            sieves(j, m, tests.last().formal()) && sifts(m, from, tests.drop_last());
        assert(tests.drop_last() =~= tests_of(filters.drop_last()));
        assert(tests.last() == filters.last().0);
        lemma_sifts_filtered(m, from, filters.drop_last(), *p->Filter_input);
    }
}

/// The plan under some nodes of filters.
pub(super) open spec fn plan_under(p: means::Plan, n: nat) -> means::Plan
    decreases n,
{
    if n == 0 {
        p
    } else {
        match p {
            means::Plan::Filter { input, .. } => plan_under(*input, (n - 1) as nat),
            _ => p,
        }
    }
}

/// Where it is asked.
pub(super) open spec fn scope_under(at: Scope, n: nat) -> Scope
    decreases n,
{
    if n == 0 {
        at
    } else {
        scope_under(at.part(0), (n - 1) as nat)
    }
}

/// How many nodes some filters are.
pub(super) open spec fn nodes(filters: Seq<(Predicate, ByteSpan)>) -> nat {
    if filters.len() > APART {
        1
    } else {
        filters.len()
    }
}

/// Whether a record is one that the filters are proved of: a row with it fits what the pages
/// ask, and the lines are ready of it.
pub(super) open spec fn asks_row(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    asked: spec_fn(Record) -> Asked,
    lines: Seq<Line>,
    row: Record,
) -> bool {
    &&& lines_ready(first, ctx, asked(row), lines)
    &&& forall|here: Scope|
        within(here, at) && #[trigger] here.row == row ==> fits(l, ctx, asked(row), w, here)
}

/// The filters, one node for each, leave the rows for which every part holds.
#[verifier::spinoff_prover]
proof fn lemma_filtered(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    lines: Seq<Line>,
    asked: spec_fn(Record) -> Asked,
    from: formal::Json,
    p: means::Plan,
    n: nat,
)
    requires
        n <= filters.len(),
        are_conditions(first, l, ctx, filters, of, lines),
        is_filtered(from, filters.take(n as int), p),
        table(w, plan_under(p, n), scope_under(at, n)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> asks_row(
                first,
                l,
                ctx,
                w,
                at,
                asked,
                lines,
                (#[trigger] rows[i]).row,
            ),
    ensures
        says_plan(from, plan_under(p, n)),
        table(w, p, at) == match table(w, plan_under(p, n), scope_under(at, n)) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                kept(rows, |row: Record| all_hold(asked(row), of.take(n as int))),
            ),
        },
    decreases n,
{
    hide(fits);
    hide(lines_ready);
    let every = |row: Record| all_hold(asked(row), of.take(n as int));
    if n == 0 {
        if let Ok(rows) = table(w, p, at) {
            assert(forall|row: Record| #[trigger] every(row));
            lemma_filter_all(rows, |one: Tuple| every(one.row));
            assert(kept(rows, every) == rows);
        }
    } else {
        let less = (n - 1) as nat;
        let now = filters.take(n as int);
        assert(now.drop_last() =~= filters.take(less as int));
        assert(now.last() == filters[less as int]);
        let under = *p->Filter_input;
        let there = at.part(0);
        assert(within(there, at));
        assert forall|row: Record|
            asks_row(first, l, ctx, w, at, asked, lines, row) implies #[trigger] asks_row(
            first,
            l,
            ctx,
            w,
            there,
            asked,
            lines,
            row,
        ) by {
            assert forall|here: Scope|
                within(here, there) && #[trigger] here.row == row implies fits(
                l,
                ctx,
                asked(row),
                w,
                here,
            ) by {
                assert(within(here, at));
            }
        }
        lemma_filtered(first, l, ctx, w, there, filters, of, lines, asked, from, under, less);
        let good = |row: Record| asks_row(first, l, ctx, w, at, asked, lines, row);
        let last = |row: Record| holds(asked(row), of[less as int], 0);
        let before = |row: Record| all_hold(asked(row), of.take(less as int));
        assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
            w,
            p->Filter_condition,
            here,
            last(here.row),
        ) by {
            assert(fits(l, ctx, asked(here.row), w, here));
            assert(true_when(
                w,
                filters[less as int].0,
                here,
                holds(asked(here.row), of[less as int], 0),
            ));
        }
        let base = table(w, plan_under(p, n), scope_under(at, n));
        if let Ok(rows) = table(w, under, there) {
            let all = base->Ok_0;
            assert(rows == kept(all, before));
            assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
                lemma_filter_has(all, |one: Tuple| before(one.row), rows[i]);
                assert(rows.contains(rows[i]));
                let j = choose|j: int| 0 <= j < all.len() && all[j] == rows[i];
                assert(good(all[j].row));
            }
        }
        lemma_filter_on(w, p, at, last, good);
        assert(scope_under(there, less) == scope_under(at, n));
        assert(plan_under(under, less) == plan_under(p, n));
        if let Ok(all) = base {
            lemma_kept_twice(all, before, last);
            let both = |row: Record| before(row) && last(row);
            assert forall|row: Record| #[trigger] both(row) == every(row) by {
                let (a, b) = (of.take(less as int), of.take(n as int));
                assert(forall|k: int| 0 <= k < less ==> a[k] == b[k]);
                assert(b[less as int] == of[less as int]);
            }
            lemma_kept_same(all, both, every);
            assert(table(w, under, there) == Ok::<Table, Stop>(kept(all, before)));
            assert(table(w, p, at) == Ok::<Table, Stop>(kept(kept(all, before), last)));
        }
    }
}

/// The filters of `condition` leave the rows for which the pages say that it is met, where each
/// row below them fits what the pages ask of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_condition_keeps(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    lines: Seq<Line>,
    asked: spec_fn(Record) -> Asked,
    from: formal::Json,
    p: means::Plan,
)
    requires
        are_conditions(first, l, ctx, filters, of, lines),
        is_sifted(from, filters, p),
        table(w, plan_under(p, nodes(filters)), scope_under(at, nodes(filters))) matches Ok(rows)
            ==> forall|i: int|
            0 <= i < rows.len() ==> asks_row(
                first,
                l,
                ctx,
                w,
                at,
                asked,
                lines,
                (#[trigger] rows[i]).row,
            ),
    ensures
        says_plan(from, plan_under(p, nodes(filters))),
        table(w, p, at) == match table(
            w,
            plan_under(p, nodes(filters)),
            scope_under(at, nodes(filters)),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                kept(rows, |row: Record| condition_met(asked(row), lines)),
            ),
        },
{
    hide(fits);
    hide(lines_ready);
    hide(condition_met);
    let n = nodes(filters);
    let base = table(w, plan_under(p, n), scope_under(at, n));
    let all = |row: Record| all_hold(asked(row), of);
    let good = |row: Record| asks_row(first, l, ctx, w, at, asked, lines, row);
    if filters.len() > APART {
        reveal_with_fuel(plan_under, 2);
        reveal_with_fuel(scope_under, 2);
        let tests = tests_of(filters);
        assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
            w,
            p->Filter_condition,
            here,
            all(here.row),
        ) by {
            let q = asked(here.row);
            let ps = p->Filter_condition->All_0;
            assert(fits(l, ctx, q, w, here));
            let hold = Seq::new(of.len(), |k: int| holds(q, of[k], 0));
            assert forall|k: int| 0 <= k < ps.len() implies tells(
                w,
                #[trigger] ps[k],
                here,
                hold[k],
            ) by {
                assert(tests[k] == filters[k].0);
                assert(true_when(w, filters[k].0, here, holds(q, of[k], 0)));
                assert(says(tests[k].formal(), ps[k]));
            }
            lemma_all_tells(w, ps, here, hold);
            assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) == all_hold(q, of)) by {
                if all_hold(q, of) {
                    assert(forall|k: int| 0 <= k < hold.len() ==> holds(q, #[trigger] of[k], 0));
                }
                if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
                    assert forall|k: int| 0 <= k < of.len() implies holds(
                        q,
                        #[trigger] of[k],
                        0,
                    ) by {
                        assert(hold[k]);
                    }
                }
            }
        }
        lemma_filter_on(w, p, at, all, good);
    } else {
        assert(filters.take(filters.len() as int) =~= filters);
        assert(of.take(of.len() as int) =~= of);
        lemma_filtered(first, l, ctx, w, at, filters, of, lines, asked, from, p, n);
    }
    if let Ok(rows) = base {
        lemma_kept_same(rows, all, |row: Record| condition_met(asked(row), lines));
    }
}

/// Two tests that say the same of the rows there are leave the same.
proof fn lemma_kept_same(rows: Table, a: spec_fn(Record) -> bool, b: spec_fn(Record) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> a((#[trigger] rows[i]).row) == b(rows[i].row),
    ensures
        kept(rows, a) == kept(rows, b),
{
    crate::told::algebra::lemma_kept_agree(rows, a, b);
}

} // verus!
