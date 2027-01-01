//! The rows that a rule without a group keeps: one for each choice of events.
//!
//! What is proved: the `keep` that stands behind the rows for which `condition` is met leaves
//! one row for each combination of ids that the events of those rows have, and that row is one of
//! them ([`lemma_kept_once`]); which of the copies of an event it is, is the engine's pick.
//!
//! So a rule that joins events, or copies them, gives of its joined rows one for each choice of
//! events of which some row meets the condition ([`lemma_events_once`], over
//! `found_events::lemma_events_found`), each with what the pages say of the detection in its place
//! (`page::rows_fit`).
//!
//! The pages ask the condition of one row of the events, `after::first_of`. Where the copies
//! are not asked alike that is another answer than this.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Stop, Table, taken};
use opentide_semantics::equation::keep_is;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group as Alike, as_keys, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Record, Value};
use opentide_yaral::reading::Part;
use vstd::prelude::*;

use super::conditions::are_conditions;
use super::event_row::lines_leave_room;
use super::fits::{fits, has_own, proved_in, stands_here};
use super::found::stands_over;
use super::found_events::{events_ask, events_found, lemma_events_found};
use super::group_row::{comes_before, in_turn};
use super::keyed::{are_ids, lemma_id_worth};
use super::lines::{Steps, steps_through};
use super::meaning::fields::{looked, record, seen};
use super::meaning::stages::after::{Found, one_of_each};
use super::meaning::stages::conditions::condition_met;
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::Group;
use super::page::{
    all_in, is_a_row, lemma_one_of_each, lemma_one_worth, lemma_picked_fit, row_at, rows_fit,
    same_picked,
};
use super::plans::{are_behind, keeps_once};
use super::steps::{is_over, lemma_keep_read};
use super::tail::After;
use super::{Ctx, Lowering};
use crate::form::{Predicate, Term, Value as _};
use crate::made::{says_plan, says_term};
use crate::told::groups::{is_grouped, is_some_of, keys_by, lemma_keep_each_on, lemma_one_key_in};
use crate::told::rows::within;
use crate::told::{gives, worth};

verus! {

/// The ids of the events of a row, of the inputs whose rows have one.
pub(super) open spec fn ids_of(l: Lowering, of: Seq<int>, f: Found) -> Seq<Value> {
    Seq::new(of.len(), |c: int| looked(record(seen(f.asked, l.inputs@[of[c]].var@)), "$id"@))
}

/// The ids of the events of each of some rows, as they are compared.
pub(super) open spec fn ids_by(l: Lowering, of: Seq<int>, found: Seq<Found>) -> Seq<Seq<Key>> {
    found.map_values(|f: Found| as_keys(ids_of(l, of, f)))
}

/// Whether a row has an event of each input whose rows have ids, or of one that may be absent.
pub(super) open spec fn events_stand(l: Lowering, f: Found) -> bool {
    forall|i: int|
        0 <= i < l.inputs@.len() && has_own((#[trigger] l.inputs@[i]).source) ==> stands_here(
            l,
            Ctx::Above,
            f.asked,
            i,
        )
}

/// Whether some rows are one of others for each choice of events that those have.
pub(super) open spec fn is_once(
    l: Lowering,
    of: Seq<int>,
    rows: Table,
    found: Seq<Found>,
    out: Table,
    after: Seq<Found>,
) -> bool {
    exists|which: Seq<int>| #[trigger]
        one_of_each(ids_by(l, of, found), which) && out == those(rows, which) && after
            == which.map_values(|i: int| found[i])
}

/// The ids of the row with a record.
spec fn ids_on(l: Lowering, of: Seq<int>, rows: Table, found: Seq<Found>) -> spec_fn(Record) -> Seq<
    Value,
> {
    |row: Record| ids_of(l, of, found[row_at(rows, row)])
}

/// The keys of the `keep` give the ids of the events of each row.
#[verifier::spinoff_prover]
proof fn lemma_ids_give(
    l: Lowering,
    keys: Seq<(String, Term)>,
    of: Seq<int>,
    w: World,
    at: Scope,
    rows: Table,
    found: Seq<Found>,
    xs: Seq<means::Term>,
)
    requires
        are_ids(l, keys, of, l.inputs@.len()),
        rows_fit(l, Ctx::Above, w, at, rows, found),
        super::steps::keys_read(keys.map_values(|key: (String, Term)| key.1), xs),
        forall|i: int| 0 <= i < found.len() ==> events_stand(l, #[trigger] found[i]),
    ensures
        forall|here: Scope, k: int|
            within(here, at) && is_a_row(rows, here.row) && 0 <= k < xs.len() ==> #[trigger] gives(
                w,
                xs[k],
                here,
                ids_on(l, of, rows, found)(here.row)[k],
            ),
        forall|i: int|
            0 <= i < rows.len() ==> ids_on(l, of, rows, found)((#[trigger] rows[i]).row) == ids_of(
                l,
                of,
                found[i],
            ),
{
    hide(fits);
    let values = ids_on(l, of, rows, found);
    let terms = keys.map_values(|key: (String, Term)| key.1);
    assert forall|i: int, here: Scope, k: int|
        #![trigger gives(w, xs[k], here, ids_of(l, of, found[i])[k])]
        0 <= i < rows.len() && within(here, at) && here.row == rows[i].row && 0 <= k
            < xs.len() implies gives(w, xs[k], here, ids_of(l, of, found[i])[k]) by {
        let f = found[i];
        assert(fits(l, Ctx::Above, f.asked, w, here));
        assert(events_stand(l, f));
        assert(has_own(l.inputs@[of[k]].source));
        assert(terms[k] == keys[k].1);
        assert(stands_here(l, Ctx::Above, f.asked, of[k]));
        lemma_id_worth(l, keys, of, k, f.asked, w, here);
        assert(worth(w, terms[k], here, ids_of(l, of, f)[k]));
        assert(says_term(terms[k].formal(), xs[k]));
    }
    assert forall|here: Scope, k: int|
        within(here, at) && is_a_row(rows, here.row) && 0 <= k < xs.len() implies #[trigger] gives(
        w,
        xs[k],
        here,
        values(here.row)[k],
    ) by {
        let i = row_at(rows, here.row);
        assert(gives(w, xs[k], here, ids_of(l, of, found[i])[k]));
    }
    assert forall|i: int| 0 <= i < rows.len() implies values((#[trigger] rows[i]).row) == ids_of(
        l,
        of,
        found[i],
    ) by {
        let here = Scope { row: rows[i].row, ..at };
        assert(is_a_row(rows, here.row));
        let j = row_at(rows, here.row);
        let (a, b) = (ids_of(l, of, found[j]), ids_of(l, of, found[i]));
        assert forall|k: int| 0 <= k < of.len() implies #[trigger] a[k] == b[k] by {
            assert(gives(w, xs[k], here, a[k]));
            assert(gives(w, xs[k], here, b[k]));
            lemma_one_worth(w, xs[k], here, a[k], b[k]);
        }
        assert(a =~= b);
    }
}

/// Each thing that a filter leaves is one that was there.
proof fn lemma_left_of<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    ensures
        forall|i: int|
            0 <= i < s.filter(f).len() ==> exists|k: int|
                0 <= k < s.len() && #[trigger] s[k] == #[trigger] s.filter(f)[i],
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        lemma_left_of(rest, f);
        assert forall|i: int| 0 <= i < s.filter(f).len() implies exists|k: int|
            0 <= k < s.len() && #[trigger] s[k] == #[trigger] s.filter(f)[i] by {
            if i < rest.filter(f).len() {
                let k = choose|k: int|
                    0 <= k < rest.len() && #[trigger] rest[k] == rest.filter(f)[i];
                assert(s[k] == s.filter(f)[i]);
            } else {
                assert(s[s.len() - 1] == s.filter(f)[i]);
            }
        }
    }
}

/// Which inputs the `keep` reads the ids of.
pub(super) proof fn lemma_ids_kept(l: Lowering, step: After) -> (of: Seq<int>)
    requires
        keeps_once(l, step),
    ensures
        are_kept_ids(l, step, of),
{
    let per = match step {
        After::Keep(_, per, _) => per,
        _ => arbitrary(),
    };
    let (keys, of) = choose|keys: Seq<(String, Term)>, of: Seq<int>| #[trigger]
        are_ids(l, keys, of, l.inputs@.len()) && per.of() == keys.map_values(
            |key: (String, Term)| key.1,
        );
    assert(reads_ids(l, step, keys, of));
    of
}

/// The plan that the `keep` stands over.
proof fn lemma_keep_over(
    l: Lowering,
    step: After,
    from: formal::Json,
    j: formal::Json,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        is_over(j, step, from),
        keeps_once(l, step),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input, .. } && says_plan(from, *input) && (table(
            w,
            *input,
            at.part(0),
        ) matches Err(stop) ==> table(w, p, at) == Err::<Table, Stop>(stop)),
{
    let (per, order) = match step {
        After::Keep(_, per, order) => (per, order),
        _ => arbitrary(),
    };
    lemma_keep_read(j, from, 1, per, order, p);
    keep_is(w, p, at);
}

/// Whether a `keep` is by these keys, the ids of these inputs.
pub(super) open spec fn reads_ids(
    l: Lowering,
    step: After,
    keys: Seq<(String, Term)>,
    of: Seq<int>,
) -> bool {
    &&& are_ids(l, keys, of, l.inputs@.len())
    &&& step matches After::Keep(_, per, _) && per.of() == keys.map_values(
        |key: (String, Term)| key.1,
    )
}

/// Whether a `keep` is by the ids of these inputs.
pub(super) open spec fn are_kept_ids(l: Lowering, step: After, of: Seq<int>) -> bool {
    exists|keys: Seq<(String, Term)>| #[trigger] reads_ids(l, step, keys, of)
}

/// The rows of the pages for which the condition is met.
pub(super) open spec fn those_met(ctx: Pages, groups: Seq<Group>) -> Seq<Found> {
    events_found(ctx, groups).filter(|f: Found| condition_met(f.asked, ctx.query.condition@))
}

/// The `keep` behind the rows of a rule without a group leaves one of the rows of each choice of
/// events.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_kept_once(
    l: Lowering,
    of: Seq<int>,
    step: After,
    from: formal::Json,
    j: formal::Json,
    w: World,
    p: means::Plan,
    at: Scope,
    found: Seq<Found>,
)
    requires
        is_over(j, step, from),
        keeps_once(l, step),
        are_kept_ids(l, step, of),
        says_plan(j, p),
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> rows_fit(
            l,
            Ctx::Above,
            w,
            at,
            rows,
            found,
        ),
        forall|i: int| 0 <= i < found.len() ==> events_stand(l, #[trigger] found[i]),
    ensures
        p matches means::Plan::Keep { input, .. } && says_plan(from, *input) && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|after: Seq<Found>| #[trigger]
                is_once(l, of, rows, found, out, after) && same_picked(rows, found, out, after),
        },
{
    hide(rows_fit);
    hide(events_stand);
    let (n, per, order) = match step {
        After::Keep(n, per, order) => (n, per, order),
        _ => arbitrary(),
    };
    let keys = choose|keys: Seq<(String, Term)>| #[trigger] reads_ids(l, step, keys, of);
    lemma_keep_read(j, from, 1, per, order, p);
    let by = p->Keep_per;
    assert(p->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
    keep_is(w, p, at);
    if let Ok(rows) = table(w, *p->Keep_input, at.part(0)) {
        lemma_ids_give(l, keys, of, w, at, rows, found, by.terms);
        let values = ids_on(l, of, rows, found);
        let good = |row: Record| is_a_row(rows, row);
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
        lemma_keep_each_on(w, p, at, values, good);
        let out = table(w, p, at)->Ok_0;
        let by_keys = keys_by(w.env, by, values);
        let (groups, picked) = choose|groups: Seq<Alike>, picked: Seq<Seq<int>>|
            #![trigger groups.len(), picked.len()]
            {
                &&& is_grouped(rows, by_keys, groups)
                &&& picked.len() == groups.len()
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_some_of(
                        #[trigger] picked[g],
                        groups[g].rows,
                        taken(w.env, p->Keep_n),
                    )
                &&& out == those(rows, picked.flatten())
            };
        assert(rows.len() == found.len()) by {
            reveal(rows_fit);
        }
        let ids = ids_by(l, of, found);
        assert forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() implies by_keys(rows[i].row)
            == seq![crate::told::windowed::ones(values(rows[i].row))] && ids[i] == as_keys(
            values(rows[i].row),
        ) by {
            lemma_one_key_in(values(rows[i].row));
        }
        lemma_one_of_each(rows, by_keys, values, ids, groups, picked);
        let which = picked.flatten();
        let after = which.map_values(|i: int| found[i]);
        assert(all_in(which, rows.len()));
        assert(is_once(l, of, rows, found, out, after));
        assert(same_picked(rows, found, out, after));
    }
}

/// The rows of a rule without a group that joins events or copies them: of the rows of
/// `lemma_events_found`, which are those that meet the condition, one for each choice of events.
/// `ids` are the inputs whose ids the `keep` reads ([`lemma_ids_kept`]).
/// What stands behind it (`dedup`, `order`, `limit` and `select`) is over this plan, `next`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_events_once(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    w: World,
    step: After,
    ids: Seq<int>,
    next: formal::Json,
    mid: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term, ByteSpan)>,
    filters: Seq<(Predicate, ByteSpan)>,
    parts: Seq<Part>,
    p: means::Plan,
    at: Scope,
) -> (source: (means::Plan, Scope))
    requires
        are_kept_ids(l, step, ids),
        steps_through(steps, ctx.query.outcome@, grouped, false),
        proved_in(steps.at[0]),
        in_turn(ctx.query.outcome@, 0),
        columns == steps.made[ctx.query.outcome@.len() as int].rows,
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        l.defined == steps.at[ctx.query.outcome@.len() as int].defined,
        lines_leave_room(steps, ctx.query.outcome@, l),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            l,
            Ctx::Above,
            filters,
            parts,
            ctx.query.condition@,
        ),
        stands_over(mid, from, columns, filters),
        is_over(next, step, mid),
        keeps_once(l, step),
        says_plan(next, p),
    ensures
        says_plan(from, source.0),
        within(source.1, at),
        table(w, source.0, source.1) matches Err(stop) ==> table(w, p, at) == Err::<Table, Stop>(
            stop,
        ),
        table(w, source.0, source.1) matches Ok(rows) ==> forall|groups: Seq<Group>| #[trigger]
            events_ask(steps, l, ctx, w, at.part(0), rows, groups) && (forall|i: int|
                0 <= i < groups.len() ==> events_stand(l, #[trigger] events_found(ctx, groups)[i]))
                ==> (table(w, p, at) matches Ok(out) && exists|met: Table, after: Seq<Found>|
             #[trigger]
                is_once(l, ids, met, those_met(ctx, groups), out, after) && same_picked(
                    met,
                    those_met(ctx, groups),
                    out,
                    after,
                ) && rows_fit(l, Ctx::Above, w, at, met, those_met(ctx, groups)) && rows_fit(
                    l,
                    Ctx::Above,
                    w,
                    at,
                    out,
                    after,
                )),
{
    hide(steps_through);
    hide(are_ids);
    hide(keeps_once);
    hide(are_conditions);
    hide(stands_over);
    hide(rows_fit);
    hide(events_ask);
    hide(is_once);
    hide(same_picked);
    lemma_keep_over(l, step, mid, next, w, p, at);
    let input = *p->Keep_input;
    let source = lemma_events_found(
        steps,
        l,
        ctx,
        grouped,
        w,
        mid,
        from,
        columns,
        filters,
        parts,
        input,
        at.part(0),
    );
    if let Ok(rows) = table(w, source.0, source.1) {
        assert forall|groups: Seq<Group>| #[trigger]
            events_ask(steps, l, ctx, w, at.part(0), rows, groups) && (forall|i: int|
                0 <= i < groups.len() ==> events_stand(
                    l,
                    #[trigger] events_found(ctx, groups)[i],
                )) implies (table(w, p, at) matches Ok(out) && exists|met: Table, after: Seq<Found>|
         #[trigger]
            is_once(l, ids, met, those_met(ctx, groups), out, after) && same_picked(
                met,
                those_met(ctx, groups),
                out,
                after,
            ) && rows_fit(l, Ctx::Above, w, at, met, those_met(ctx, groups)) && rows_fit(
                l,
                Ctx::Above,
                w,
                at,
                out,
                after,
            )) by {
            let found = events_found(ctx, groups);
            let left = those_met(ctx, groups);
            let met = table(w, input, at.part(0))->Ok_0;
            assert(rows_fit(l, Ctx::Above, w, at.part(0), met, left));
            assert(rows_fit(l, Ctx::Above, w, at, met, left)) by {
                reveal(rows_fit);
                assert forall|here: Scope| #[trigger] within(here, at) implies within(
                    here,
                    at.part(0),
                ) by {}
            }
            assert forall|i: int| 0 <= i < left.len() implies events_stand(
                l,
                #[trigger] left[i],
            ) by {
                let test = |f: Found| condition_met(f.asked, ctx.query.condition@);
                lemma_left_of(found, test);
                let k = choose|k: int| 0 <= k < found.len() && #[trigger] found[k] == left[i];
                assert(events_stand(l, found[k]));
            }
            lemma_kept_once(l, ids, step, mid, next, w, p, at, left);
            let out = table(w, p, at)->Ok_0;
            let after = choose|after: Seq<Found>| #[trigger]
                is_once(l, ids, met, left, out, after) && same_picked(met, left, out, after);
            assert(is_once(l, ids, met, left, out, after) && same_picked(met, left, out, after));
            lemma_picked_fit(l, Ctx::Above, w, at, met, left, out, after);
        }
    }
    source
}

/// The first of some steps stands over the rows, and the others over it.
pub(super) proof fn lemma_first_behind(
    j: formal::Json,
    from: formal::Json,
    steps: Seq<(After, ByteSpan)>,
) -> (next: formal::Json)
    requires
        steps.len() > 0,
        are_behind(j, from, steps),
    ensures
        is_over(next, steps[0].0, from),
        are_behind(j, next, steps.skip(1)),
    decreases steps.len(),
{
    let m = choose|m: formal::Json| #[trigger]
        is_over(j, steps.last().0, m) && are_behind(m, from, steps.drop_last());
    if steps.len() == 1 {
        assert(steps.skip(1).len() == 0);
        j
    } else {
        let next = lemma_first_behind(m, from, steps.drop_last());
        let rest = steps.skip(1);
        assert(rest.drop_last() =~= steps.drop_last().skip(1));
        assert(rest.last() == steps.last());
        next
    }
}

} // verus!
