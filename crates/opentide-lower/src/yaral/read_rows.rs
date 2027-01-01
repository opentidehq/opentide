//! The rows of one event variable below any join: what its input sets and unnests, the
//! columns of the placeholders that the lines about it assign, and those rows of which the
//! lines about it alone hold.
//!
//! What is proved ([`lemma_read_rows`]): the rows that [`over_input`] leaves are those of the
//! copies of the events that the meaning makes, of which the filters hold, each as often, with
//! the value of each placeholder in its column; and with the events of a variable of the
//! meaning they are the ways to give it a row ([`lemma_options`], `stages::events::options`).
//! That a filter's test is what its line says of the copy is a premise, of the rows that the
//! input makes ([`made_for`]) and no other: `yaral::expr` proves it of a test on a row that
//! `fits`.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs::lemma_filter_permuted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, one, over};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside::lemma_one_answer;
#[cfg(verus_keep_ghost)]
use super::event_rows::{Layout, event_shaped, has_no_element, many};
use super::fields::{Input, Source};
#[cfg(verus_keep_ghost)]
use super::fits::own_root;
#[cfg(verus_keep_ghost)]
use super::laid::{
    copies_none, copying, laid_out, layout_of, lemma_input_copies, message_at, opens_for, unders,
};
#[cfg(verus_keep_ghost)]
use super::matched::{
    along, lemma_along_filter, lemma_along_flatten, lemma_flatten_permuted, matched,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, From, Typing};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{rootless, steps_of, zero};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::copies::{Copy, copies_of, unnested};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::data;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Bound, Ctx, excluded, options, rows_of, source_of};
#[cfg(verus_keep_ghost)]
use super::node_rows::{
    chained, copied_plainly, copies_by, event_of, last_of, row_of_copy, rows_of_event,
};
#[cfg(verus_keep_ghost)]
use super::opened::each_of;
use super::shape::{filtered, mapped};
#[cfg(verus_keep_ghost)]
use super::sifted::{
    all_hold, is_read, lemma_sifted_rows, lemma_terms_read, lemma_tests_read, lemma_turned_rows,
    pairs_with, sets_turned, sifted, tests_told, turned, turned_told,
};
#[cfg(verus_keep_ghost)]
use super::spelled::unique::reader_steps;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{kept, tells, true_when, worth};

/// The rows of an input over those of its source: what it sets and unnests, unless it is a
/// stage, whose rows have their columns, then the placeholders' columns, then the filters.
#[verus_spec(r =>
    ensures
        reads_over(
            *one,
            r.formal(),
            base.formal(),
            bound@.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1)),
            filters@.map_values(|f: (Predicate, ByteSpan)| f.0),
        ),
)]
pub(super) fn over_input(
    one: &Input,
    base: Plan,
    bound: Vec<(String, Term, ByteSpan)>,
    filters: Vec<(Predicate, ByteSpan)>,
    at: ByteSpan,
) -> Plan {
    let plan = match &one.source {
        Source::Stage(_) => base,
        _ => one.plan(base, at),
    };
    proof_decl! { let ghost first = plan.formal(); }
    let plan = mapped(plan, bound);
    proof_decl! { let ghost second = plan.formal(); }
    let r = filtered(plan, filters);
    proof! {
        assert(sets_turned(second, first, bound@.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1))));
    }
    r
}

verus! {

/// Whether a plan is that of an input's rows over its source.
pub(super) open spec fn reads_over(
    one: Input,
    j: formal::Json,
    from: formal::Json,
    bound: Seq<(String, Term)>,
    tests: Seq<Predicate>,
) -> bool {
    exists|m: formal::Json, k: formal::Json|
        #![trigger sifted(j, m, tests), sets_turned(m, k, bound)]
        sifted(j, m, tests) && sets_turned(m, k, bound) && if one.source is Stage {
            k == from
        } else {
            chained(
                one.depths@,
                k,
                from,
                one.depths@.len() as int,
                last_of(one.depths@, one.depths@.len() as int),
            )
        }
}

/// What the rows of an input are read from: the input, its source and what it is asked.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Reads {
    pub q: Asked,
    pub input: Input,
    pub came: From,
    /// What the module is evaluated in, and what each of its places can read besides a row.
    pub world: World,
    pub at: Scope,
    /// The rows of the source.
    pub events: Table,
    /// The columns of the placeholders.
    pub bound: Seq<(String, Term)>,
    /// What they hold for each event and copy.
    pub values: spec_fn(Bound) -> Seq<Value>,
}

/// The rows that the columns and lists of an input make of one event, one for each copy that its
/// layout has.
pub(super) open spec fn made_of(r: Reads, e: Tuple) -> Table {
    let l = layout_of(r.input);
    let n = l.reads.len() as int;
    event_of(r.world, r.at, l, r.input.depths@, n, many(l, n))(e)
}

/// Whether a row is the one that an input makes of an event for a copy. That fixes each of its
/// columns, also one of a path with a key or a place (`additional.fields["k"]`): it holds what
/// its term is worth on the row of the levels below it.
pub(super) open spec fn made_for(r: Reads, t: Tuple, e: Tuple, c: Copy) -> bool {
    exists|i: int|
        0 <= i < made_of(r, e).len() && i < copies_by(layout_of(r.input), e.row).len()
            && #[trigger] made_of(r, e)[i] == t && copies_by(layout_of(r.input), e.row)[i] == c
}

/// Whether a row is that of an event and copy, before a placeholder is set: the one that the
/// input makes for them, with the values of the copy.
pub(super) open spec fn bare_row(r: Reads, t: Tuple, b: Bound) -> bool {
    b.row < r.events.len() && made_for(r, t, r.events[b.row as int], b.copy) && row_of_copy(
        r.q,
        layout_of(r.input),
        own_root(r.input.source),
        r.came,
        r.events[b.row as int],
        b.copy,
        t,
    )
}

/// Whether some row of an event and copy, before a placeholder is set, has these columns.
spec fn bare_at(r: Reads, b: Bound, row: Record) -> bool {
    exists|t: Tuple| #[trigger] bare_row(r, t, b) && t.row == row
}

/// Whether a row is that of an event and copy, with the placeholders' columns.
pub(super) open spec fn row_is(r: Reads, t: Tuple, b: Bound) -> bool {
    exists|bare: Tuple| #[trigger]
        bare_row(r, bare, b) && t == (Tuple {
            row: over(bare.row, pairs_with(r.bound, (r.values)(b))),
            ..bare
        })
}

/// Every event with each copy that the meaning makes of it for some paths.
pub(super) open spec fn all_bounds(came: From, events: Table, read: Seq<Path>) -> Seq<Bound> {
    Seq::new(
        events.len(),
        |i: int|
            copies_of(came, events[i].row, read).map_values(
                |c: Copy| Bound { row: i as nat, copy: c },
            ),
    ).flatten()
}

/// Whether some tests all hold of an event and copy.
pub(super) open spec fn bound_holds(n: int, hold: spec_fn(int, Bound) -> bool) -> spec_fn(
    Bound,
) -> bool {
    |b: Bound| forall|k: int| 0 <= k < n ==> #[trigger] hold(k, b)
}

/// Whether the terms of the placeholders are worth what they hold, on each row of each event
/// and copy.
pub(super) open spec fn bound_told(r: Reads) -> bool {
    forall|t: Tuple, b: Bound| #[trigger]
        bare_row(r, t, b) ==> turned_told(r.world, r.bound, r.at, t.row, (r.values)(b))
}

/// Whether the tests are true where they hold, on each row of each event and copy.
pub(super) open spec fn sifting_told(
    r: Reads,
    tests: Seq<Predicate>,
    hold: spec_fn(int, Bound) -> bool,
) -> bool {
    forall|t: Tuple, b: Bound, k: int|
        #![trigger row_is(r, t, b), tests[k]]
        row_is(r, t, b) && 0 <= k < tests.len() ==> true_when(
            r.world,
            tests[k],
            Scope { row: t.row, ..r.at },
            hold(k, b),
        )
}

/// The rows of one event variable. For each event and copy that the meaning makes for the
/// paths `read`, and of which each test holds, there is one row, as often, with the values
/// of the copy in the columns that the input set (`row_of_copy`) and those of the
/// placeholders in theirs; and there is no other. It stops where its source does.
pub(super) proof fn lemma_read_rows(
    r: Reads,
    read: Seq<Path>,
    tests: Seq<Predicate>,
    hold: spec_fn(int, Bound) -> bool,
    from: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
) -> (source: (means::Plan, Scope))
    requires
        r.q.env == r.world.env,
        within(at, r.at),
        one(zero(r.q, Typing::Unknown)) == zero(r.q, Typing::Unknown),
        !(r.input.source is Stage),
        laid_out(r.input.depths@, message_at(r.input.source)),
        opens_for(r.input.depths@, message_at(r.input.source), unders(copying(r.came, read))),
        forall|i: int|
            0 <= i < read.len() ==> copies_none(r.came, #[trigger] read[i]) || copied_plainly(
                r.came,
                own_root(r.input.source),
                read[i],
            ) && reader_steps(rootless(steps_of(read[i]))),
        reads_over(r.input, j, from, r.bound, tests),
        says_plan(j, p),
        forall|i: int|
            0 <= i < r.events.len() ==> event_shaped(
                layout_of(r.input),
                (#[trigger] r.events[i]).row,
            ) && has_no_element(r.events[i].row),
        bound_told(r),
        sifting_told(r, tests, hold),
    ensures
        says_plan(from, source.0),
        within(source.1, r.at),
        match table(r.world, source.0, source.1) {
            Err(stop) => table(r.world, p, at) == Err::<Table, Stop>(stop),
            Ok(events) => events == r.events ==> (table(r.world, p, at) matches Ok(rows) && matched(
                rows,
                all_bounds(r.came, r.events, read).filter(bound_holds(tests.len() as int, hold)),
                |t: Tuple, b: Bound| row_is(r, t, b),
            )),
        },
{
    let (w, s) = (r.world, r.at);
    let (m, k) = choose|m: formal::Json, k: formal::Json|
        #![trigger sifted(j, m, tests), sets_turned(m, k, r.bound)]
        sifted(j, m, tests) && sets_turned(m, k, r.bound) && chained(
            r.input.depths@,
            k,
            from,
            r.input.depths@.len() as int,
            last_of(r.input.depths@, r.input.depths@.len() as int),
        );
    let n = tests.len() as int;
    // A row says by itself whether a test holds, and what a placeholder is: the test and the
    // term are the same for all copies that have the row.
    let holds = |k: int, row: Record|
        exists|t: Tuple, b: Bound| #[trigger] row_is(r, t, b) && t.row == row && hold(k, b);
    let good = |row: Record| exists|t: Tuple, b: Bound| #[trigger] row_is(r, t, b) && t.row == row;
    lemma_tests_read(j, m, tests, p);
    assert forall|row: Record| #[trigger] good(row) implies tests_told(w, tests, s, row, holds) by {
        let (t, b) = choose|t: Tuple, b: Bound| #[trigger] row_is(r, t, b) && t.row == row;
        assert forall|k: int| 0 <= k < tests.len() implies true_when(
            w,
            #[trigger] tests[k],
            Scope { row, ..s },
            holds(k, row),
        ) by {
            lemma_hold_once(r, tests, hold, k, t, b);
            assert(holds(k, row) == hold(k, b));
        }
    }
    let mid = lemma_sifted_rows(w, j, m, tests, p, at, s, holds, good);
    lemma_terms_read(m, k, r.bound, mid.0);
    let set = |row: Record| (r.values)(choose|b: Bound| #[trigger] bare_at(r, b, row));
    let bare = |row: Record|
        exists|t: Tuple, b: Bound| #[trigger] bare_row(r, t, b) && t.row == row;
    assert forall|row: Record| #[trigger] bare(row) implies turned_told(
        w,
        r.bound,
        s,
        row,
        set(row),
    ) by {
        let (u, c) = choose|t: Tuple, b: Bound| #[trigger] bare_row(r, t, b) && t.row == row;
        assert(bare_at(r, c, row));
        let b = choose|b: Bound| #[trigger] bare_at(r, b, row);
        let t = choose|t: Tuple| #[trigger] bare_row(r, t, b) && t.row == row;
        assert(turned_told(w, r.bound, s, t.row, (r.values)(b)));
    }
    let low = lemma_turned_rows(w, m, k, r.bound, mid.0, mid.1, s, set, bare);
    let (l, source) = lemma_input_copies(r.q, w, r.input, r.came, read, from, k, low.0, low.1, s);
    if let Ok(events) = table(w, source.0, source.1) {
        if events == r.events {
            let depth = l.reads.len() as int;
            let gives = event_of(w, s, l, r.input.depths@, depth, many(l, depth));
            let xs = events.map_values(gives);
            let ys = Seq::new(
                events.len(),
                |i: int|
                    copies_by(l, events[i].row).map_values(
                        |c: Copy| Bound { row: i as nat, copy: c },
                    ),
            );
            let zs = Seq::new(
                events.len(),
                |i: int|
                    copies_of(r.came, events[i].row, read).map_values(
                        |c: Copy| Bound { row: i as nat, copy: c },
                    ),
            );
            let is_bare = |t: Tuple, b: Bound| bare_row(r, t, b);
            assert forall|i: int| 0 <= i < xs.len() implies along(
                #[trigger] xs[i],
                ys[i],
                is_bare,
            ) by {
                assert(events[i] == r.events[i]);
                assert(rows_of_event(
                    r.q,
                    l,
                    own_root(r.input.source),
                    r.came,
                    events[i],
                    gives(events[i]),
                ));
                assert(made_of(r, events[i]) == xs[i]);
                assert forall|k: int| 0 <= k < xs[i].len() implies is_bare(
                    #[trigger] xs[i][k],
                    ys[i][k],
                ) by {
                    assert(made_of(r, events[i])[k] == xs[i][k]);
                    assert(ys[i][k].copy == copies_by(l, events[i].row)[k]);
                    assert(made_for(r, xs[i][k], events[i], ys[i][k].copy));
                }
            }
            lemma_along_flatten(xs, ys, is_bare);
            assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]).to_multiset()
                == zs[i].to_multiset() by {
                crate::told::pending::order::lemma_map_multiset(
                    copies_by(l, events[i].row),
                    copies_of(r.came, events[i].row, read),
                    |c: Copy| Bound { row: i as nat, copy: c },
                );
            }
            lemma_flatten_permuted(ys, zs);
            let (rows, bounds) = (xs.flatten(), ys.flatten());
            assert(rows == each_of(events, gives));
            assert forall|i: int| 0 <= i < rows.len() implies bare(#[trigger] rows[i].row) by {
                assert(is_bare(rows[i], bounds[i]));
            }
            let f = turned(r.bound, set);
            let wide = rows.map_values(f);
            let is = |t: Tuple, b: Bound| row_is(r, t, b);
            assert forall|i: int| 0 <= i < wide.len() implies is(#[trigger] wide[i], bounds[i]) by {
                assert(is_bare(rows[i], bounds[i]));
                lemma_set_once(r, rows[i], bounds[i], set(rows[i].row), m, k, mid.0);
            }
            assert(along(wide, bounds, is));
            assert forall|i: int| 0 <= i < wide.len() implies good(#[trigger] wide[i].row) by {
                assert(is(wide[i], bounds[i]));
            }
            let test = |t: Tuple| all_hold(n, holds)(t.row);
            let both = bound_holds(n, hold);
            assert forall|i: int| 0 <= i < wide.len() implies test(#[trigger] wide[i]) == both(
                bounds[i],
            ) by {
                assert(is(wide[i], bounds[i]));
                assert forall|k: int| 0 <= k < n implies #[trigger] holds(k, wide[i].row) == hold(
                    k,
                    bounds[i],
                ) by {
                    lemma_hold_once(r, tests, hold, k, wide[i], bounds[i]);
                }
                if both(bounds[i]) {
                    assert forall|k: int| 0 <= k < n implies #[trigger] holds(k, wide[i].row) by {
                        assert(hold(k, bounds[i]));
                    }
                }
                if test(wide[i]) {
                    assert forall|k: int| 0 <= k < n implies #[trigger] hold(k, bounds[i]) by {
                        assert(holds(k, wide[i].row));
                    }
                }
            }
            lemma_along_filter(wide, bounds, is, test, both);
            lemma_filter_permuted(bounds, zs.flatten(), both);
            assert(kept(wide, all_hold(n, holds)) == wide.filter(test));
            assert(zs.flatten() == all_bounds(r.came, r.events, read)) by {
                assert(zs =~= Seq::new(
                    r.events.len(),
                    |i: int|
                        copies_of(r.came, r.events[i].row, read).map_values(
                            |c: Copy| Bound { row: i as nat, copy: c },
                        ),
                ));
            }
        }
    }
    source
}

/// A test says one thing of a row, whichever event and copy the row is of.
proof fn lemma_hold_once(
    r: Reads,
    tests: Seq<Predicate>,
    hold: spec_fn(int, Bound) -> bool,
    k: int,
    t: Tuple,
    b: Bound,
)
    requires
        sifting_told(r, tests, hold),
        row_is(r, t, b),
        0 <= k < tests.len(),
        is_read(tests[k]),
    ensures
        (exists|u: Tuple, c: Bound| #[trigger] row_is(r, u, c) && u.row == t.row && hold(k, c))
            == hold(k, b),
        true_when(r.world, tests[k], Scope { row: t.row, ..r.at }, hold(k, b)),
{
    let there = Scope { row: t.row, ..r.at };
    assert(true_when(r.world, tests[k], there, hold(k, b)));
    let q = choose|q: means::Predicate| #[trigger] says(tests[k].formal(), q);
    if exists|u: Tuple, c: Bound| #[trigger] row_is(r, u, c) && u.row == t.row && hold(k, c) {
        let (u, c) = choose|u: Tuple, c: Bound| #[trigger]
            row_is(r, u, c) && u.row == t.row && hold(k, c);
        assert(true_when(r.world, tests[k], there, hold(k, c)));
        assert(tells(r.world, q, there, hold(k, c)) && tells(r.world, q, there, hold(k, b)));
        reveal(tells);
        assert(crate::told::alike(there, there));
    }
}

/// So does a term.
proof fn lemma_set_once(
    r: Reads,
    t: Tuple,
    b: Bound,
    values: Seq<Value>,
    m: formal::Json,
    k: formal::Json,
    p: means::Plan,
)
    requires
        bound_told(r),
        bare_row(r, t, b),
        turned_told(r.world, r.bound, r.at, t.row, values),
        sets_turned(m, k, r.bound),
        says_plan(m, p),
    ensures
        values == (r.values)(b),
{
    let own = (r.values)(b);
    assert(turned_told(r.world, r.bound, r.at, t.row, own));
    lemma_terms_read(m, k, r.bound, p);
    let n = r.bound.len() as int;
    assert forall|i: int|
        0 <= i < n && (forall|e: int|
            0 <= e < i ==> values[e] == own[e]) implies #[trigger] values[i] == own[i] by {
        let (a, c) = (pairs_with(r.bound, values).take(i), pairs_with(r.bound, own).take(i));
        assert(a =~= c);
        let there = Scope { row: over(t.row, a), ..r.at };
        assert(worth(r.world, r.bound[i].1, there, values[i]));
        assert(worth(r.world, r.bound[i].1, there, own[i]));
        let x = choose|x: means::Term| #[trigger] says_term(r.bound[i].1.formal(), x);
        lemma_one_answer(r.world, x, there, values[i], own[i]);
    }
    lemma_all_equal(values, own, n);
    assert(values =~= own);
}

/// Values that are equal wherever all before them are.
proof fn lemma_all_equal(a: Seq<Value>, b: Seq<Value>, n: int)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|i: int|
            0 <= i < n && (forall|e: int| 0 <= e < i ==> a[e] == b[e]) ==> #[trigger] a[i] == b[i],
    ensures
        forall|i: int| 0 <= i < n ==> a[i] == b[i],
    decreases n,
{
    if n > 0 {
        lemma_all_equal(a, b, n - 1);
        assert(a[n - 1] == b[n - 1]);
    }
}

/// The options of a variable are the copies of its events, where none is excluded and each is
/// kept: what [`lemma_read_rows`] says of them it says of `stages::events::options`.
pub(super) proof fn lemma_options(
    ctx: Ctx,
    var: opentide_semantics::value::Text,
    events: Table,
    keep: spec_fn(opentide_semantics::value::Text, data::Source) -> bool,
)
    requires
        rows_of(ctx, var).len() == events.len(),
        forall|i: int|
            0 <= i < events.len() ==> (#[trigger] rows_of(ctx, var)[i]).record == events[i].row
                && keep(var, rows_of(ctx, var)[i]),
        forall|i: int, c: Copy|
            0 <= i < events.len() ==> !#[trigger] excluded(
                ctx,
                var,
                rows_of(ctx, var)[i].record,
                c,
            ),
    ensures
        options(ctx, var, keep) == all_bounds(
            source_of(ctx, var),
            events,
            unnested(ctx.query, var),
        ),
{
    let rows = rows_of(ctx, var);
    let came = source_of(ctx, var);
    let read = unnested(ctx.query, var);
    let a = Seq::new(
        rows.len(),
        |i: int|
            if keep(var, rows[i]) {
                copies_of(source_of(ctx, var), rows[i].record, unnested(ctx.query, var)).filter(
                    |c: Copy| !excluded(ctx, var, rows[i].record, c),
                ).map_values(|c: Copy| Bound { row: i as nat, copy: c })
            } else {
                Seq::empty()
            },
    );
    let b = Seq::new(
        events.len(),
        |i: int|
            copies_of(came, events[i].row, read).map_values(
                |c: Copy| Bound { row: i as nat, copy: c },
            ),
    );
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(rows[i].record == events[i].row);
        opentide_semantics::algebra::seqs::lemma_filter_all(
            copies_of(came, rows[i].record, read),
            |c: Copy| !excluded(ctx, var, rows[i].record, c),
        );
    }
    assert(a =~= b);
}

} // verus!
