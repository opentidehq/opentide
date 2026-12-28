//! How many alerts a rule may raise: `cap` (specs/mir.md, "The alert level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, are_parts, is_home, keys_opens, lemma_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{self as formal, History, alert_scope, first_row, order_stays};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::cap_opens;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Placed, all_rows, ordered};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, by, ordering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{key_terms, order_terms};
use opentide_semantics::words::PastCap;

use crate::alike::alone;
use crate::by_order::{ways_by, written};
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::given::{Ended, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, lacking, lemma_open_both, lemma_open_none};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::module::{Cap, OrderKey};
use crate::option::{limit, span_above, word};
use crate::ordered::Stood;
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of, to_stood};
use crate::past::{Found, Past};
#[cfg(verus_keep_ghost)]
use crate::past::{all_below, all_rows_in, chosen_of, is_now, raised_are, raised_is, rows_in};
use crate::ranked::ranked;
#[cfg(verus_keep_ghost)]
use crate::ranked::{_VERUS_VERIFIED_ranked, are_heads};
use crate::scope::Here;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::spread::floored;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::value::record_of;
#[cfg(verus_keep_ghost)]
use crate::view::{cap_of, module_of, order_of, ordering_of};

/// What a cap makes of some alerts, by their numbers.
#[verus_verify]
pub(crate) struct Capped {
    /// Those raised.
    pub(crate) kept: Vec<usize>,
    /// Those that one more alert holds.
    pub(crate) more: Option<Vec<usize>>,
    /// Those that wait for a later run.
    pub(crate) waits: Vec<usize>,
    /// Those raised, on their own or inside the one more.
    pub(crate) known: Vec<usize>,
}

verus! {

/// Some alerts, none of which holds others.
pub open(crate) spec fn plain(of: Seq<Table>) -> Seq<(Table, bool)> {
    of.map_values(|t: Table| (t, false))
}

/// What a cap makes, to the definition.
pub open(crate) spec fn capped_of(all: Seq<Table>, c: Capped) -> (
    Seq<(Table, bool)>,
    Seq<Table>,
    Seq<Table>,
) {
    let kept = plain(chosen_of(all, c.kept@));
    (
        match c.more {
            Some(of) => kept.push((chosen_of(all, of@).flatten(), true)),
            None => kept,
        },
        chosen_of(all, c.waits@),
        chosen_of(all, c.known@),
    )
}

/// That, or why there is none.
pub open(crate) spec fn to_capped(all: Seq<Table>, r: Result<Capped, Ended>) -> Result<
    (Seq<(Table, bool)>, Seq<Table>, Seq<Table>),
    Ended,
> {
    match r {
        Ok(c) => Ok(capped_of(all, c)),
        Err(why) => Err(why),
    }
}

/// Whether these are numbers of so many.
pub open(crate) spec fn capped_below(c: Capped, n: int) -> bool {
    &&& all_below(c.kept@, n)
    &&& c.more matches Some(of) ==> all_below(of@, n)
    &&& all_below(c.waits@, n)
    &&& all_below(c.known@, n)
}

/// Whether an alert counts in the period of this length that a time is in.
pub open(crate) spec fn counts_in(r: formal::Raised, per: int, now: int) -> bool {
    !r.more && r.at / per == now / per
}

/// How many of the first do.
pub open(crate) spec fn count_in(of: Seq<formal::Raised>, per: int, now: int) -> nat {
    of.filter(|r: formal::Raised| counts_in(r, per, now)).len()
}

/// One more.
proof fn lemma_count(of: Seq<formal::Raised>, i: int, per: int, now: int)
    requires
        0 <= i < of.len(),
    ensures
        count_in(of.take(i + 1), per, now) == count_in(of.take(i), per, now) + if counts_in(
            of[i],
            per,
            now,
        ) {
            1int
        } else {
            0
        },
{
    let more = of.take(i + 1);
    assert(more.drop_last() =~= of.take(i));
    reveal(Seq::filter);
}

/// As the definition counts.
#[verifier::spinoff_prover]
proof fn lemma_counted(
    e: opentide_semantics::env::Env,
    cap: means::Cap,
    of: Seq<formal::Raised>,
    now: int,
)
    ensures
        formal::counted(e, cap, of, now) == match opentide_semantics::env::taken_if(e, cap.per) {
            Some(per) if per > 0 => count_in(of, per, now),
            _ => 0,
        },
{
    if let Some(per) = opentide_semantics::env::taken_if(e, cap.per) {
        assert((|r: formal::Raised| !r.more && r.at / per == now / per) =~= (|r: formal::Raised|
            counts_in(r, per, now)));
    }
}

} // verus!

/// How many of the alerts raised are in the period that a time is in.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(rule): Ghost<means::Alert>,
    requires
        per > 0,
    ensures
        forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) ==> r == count_in(
            h.raised, per as int, now as int),
)]
fn counted(past: &Past, per: i64, now: i64) -> usize {
    let own = floored(i128::from(now), i128::from(per));
    let mut n: usize = 0;
    let mut i: usize = 0;
    proof! {
        assert forall|h: History| count_in(#[trigger] h.raised.take(0), per as int, now as int) == 0 by {
            reveal(Seq::filter);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= i <= past.raised@.len(),
            per > 0,
            own == now as int / per as int,
            forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) ==> n == count_in(
                h.raised.take(i as int), per as int, now as int),
        decreases past.raised@.len() - i,
    ))]
    while i < past.raised.len() {
        let one = &past.raised[i];
        let is = !one.more && floored(i128::from(one.at), i128::from(per)) == own;
        proof! {
            assert forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) implies count_in(
                h.raised.take(i + 1), per as int, now as int) == n + if is { 1int } else { 0 } by {
                assert(raised_is(past.raised@[i as int], h.raised[i as int], f, rule));
                lemma_count(h.raised, i as int, per as int, now as int);
            }
        }
        if is {
            n += 1;
        }
        i += 1;
    }
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(w, *past, f, h, rule) implies h.raised.take(
            i as int) == h.raised by {
            assert(h.raised.take(i as int) =~= h.raised);
        }
    }
    n
}

verus! {

/// The first rows of some alerts, as a table.
pub open(crate) spec fn heads_of(now: Seq<Table>) -> Table {
    now.map_values(|t: Table| Tuple { row: first_row(t), behind: Set::empty() })
}

} // verus!

/// The first rows of some alerts.
#[verus_spec(r =>
    requires
        all_below(of@, all@.len() as int),
        record_of(*none) == Seq::<(opentide_semantics::value::Text, opentide_semantics::value::Value)>::empty(),
    ensures
        are_heads(r@, heads_of(chosen_of(all_rows_in(all@), of@))),
)]
fn heads<'a>(all: &'a Vec<Found>, of: &Vec<usize>, none: &'a Row) -> Vec<&'a Row> {
    let mut out: Vec<&'a Row> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost now = chosen_of(all_rows_in(all@), of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            all_below(of@, all@.len() as int),
            record_of(*none) == Seq::<(opentide_semantics::value::Text, opentide_semantics::value::Value)>::empty(),
            now == chosen_of(all_rows_in(all@), of@),
            forall|k: int| 0 <= k < i ==> first_row(#[trigger] now[k]) == record_of(*out@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let rows = &all[of[i]].rows;
        let row = if rows.is_empty() { none } else { &rows[0].row };
        proof! {
            let table = lines_of(rows@);
            assert(now[i as int] == table);
            assert(table.len() == rows@.len());
            if rows@.len() > 0 {
                assert(table[0] == line_of(rows@[0]));
            }
        }
        out.push(row);
        i += 1;
    }
    out
}

/// The numbers up to one.
#[verus_spec(r =>
    ensures
        are_rows(r@, n as int),
        r@.len() == n,
        ints_of(r@) == Seq::new(n as nat, |i: int| i),
)]
fn up_to(n: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == k,
        decreases n - i,
    ))]
    while i < n {
        out.push(i);
        i += 1;
    }
    proof! { assert(ints_of(out@) =~= Seq::new(n as nat, |i: int| i)); }
    out
}

/// The numbers from one to another.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
fn part(of: &Vec<usize>, from: usize, to: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(to - from);
    let mut i: usize = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ =~= of@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
    }
    out
}

verus! {

/// The alerts by their ranks, to the definition.
pub open(crate) spec fn by_rank(
    f: World,
    order: Seq<means::OrderKey>,
    now: Seq<Table>,
) -> opentide_semantics::env::Fate<Seq<Table>> {
    match ordered(
        f.env,
        order_stays(by(f, order)),
        heads_of(now),
        all_rows(heads_of(now)),
        alert_scope(f.run.id, 3, Seq::empty()),
    ) {
        Err(stop) => Err(stop),
        Ok(rows) => Ok(rows.map_values(|p: Placed| now[p.row])),
    }
}

/// Some numbers, or why there are none, to the definition.
pub open(crate) spec fn to_chosen(all: Seq<Table>, r: Result<Vec<usize>, Ended>) -> Result<
    Seq<Table>,
    Ended,
> {
    match r {
        Ok(of) => Ok(chosen_of(all, of@)),
        Err(why) => Err(why),
    }
}

} // verus!

/// The numbers of alerts by the ranks of some.
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Seq<Table>>,
        Ghost(n): Ghost<int>,
        Ghost(many): Ghost<nat>,
    requires
        all_below(of@, n),
        all_stand(ranks@, of@.len() as int, many),
        all.len() == n,
    ensures
        all_below(r@, n),
        chosen_of(all, r@) == all_stood(ranks@).map_values(
            |p: Placed| chosen_of(all, of@)[p.row]),
)]
fn renumbered(of: &Vec<usize>, ranks: &Vec<Stood>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::with_capacity(ranks.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ranks@.len(),
            out@.len() == i,
            all_below(of@, n),
            all_stand(ranks@, of@.len() as int, many),
            all_below(out@, n),
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == of@[ranks@[k].row as int],
        decreases ranks@.len() - i,
    ))]
    while i < ranks.len() {
        proof! { assert(ranks@[i as int].row < of@.len()); }
        out.push(of[ranks[i].row]);
        i += 1;
    }
    proof! {
        let given = all_stood(ranks@).map_values(|p: Placed| chosen_of(all, of@)[p.row]);
        assert forall|k: int| 0 <= k < out@.len() implies #[trigger] chosen_of(all, out@)[k] == given[k] by {
            assert(out@[k] == of@[ranks@[k].row as int]);
            assert(all_stood(ranks@)[k] == stood_of(ranks@[k]));
            assert(ranks@[k].row < of@.len());
        }
        assert(chosen_of(all, out@) =~= given);
    }
    out
}

/// The alerts in the order of these keys, by their numbers.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, key_terms(order_of(*order))),
        are_open(*w.env, keys_opens(*order)),
        all_below(of@, all@.len() as int),
    ensures
        forall|f: World| #[trigger] suits(*w, f) ==> agrees(
            *w,
            to_chosen(all_rows_in(all@), r),
            by_rank(f, order_of(*order), chosen_of(all_rows_in(all@), of@)),
        ),
        r matches Ok(r) ==> all_below(r@, all@.len() as int),
)]
fn in_rank(
    w: &Here<'_>,
    order: &Vec<OrderKey>,
    all: &Vec<Found>,
    of: &Vec<usize>,
) -> Result<Vec<usize>, Ended> {
    let ways = ways_by(w, order)?;
    let none: Row = Vec::new();
    proof! { assert(record_of(none) =~= Seq::empty()); }
    let heads = heads(all, of, &none);
    let rows = up_to(of.len());
    let at = alone(&none);
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost now = chosen_of(tables, of@);
        let ghost table = heads_of(now);
    }
    proof_with! { Ghost(table) }
    let found = ranked(w, order, &ways, &heads, &rows, at);
    proof_decl! { let ghost given = to_stood(found); }
    proof! {
        assert(all_rows(table) =~= ints_of(rows@));
        assert forall|f: World| #[trigger] suits(*w, f) implies agrees(
            *w, given, ordered(f.env, order_stays(by(f, order_of(*order))), table, all_rows(table),
                alert_scope(f.run.id, 3, Seq::empty()))) by {
            assert(is_here(*w, at, f, alert_scope(f.run.id, 3, Seq::empty())));
        }
    }
    let found = found?;
    proof_with! { Ghost(tables), Ghost(all@.len() as int), Ghost(ways@.len()) }
    let r = renumbered(of, &found);
    Ok(r)
}

verus! {

/// What the definition makes of a cap, once the alerts are in order.
#[verifier::spinoff_prover]
proof fn lemma_capped(
    f: World,
    rule: means::Alert,
    h: History,
    now: Seq<Table>,
    keys: Seq<means::OrderKey>,
)
    requires
        rule.cap matches Some(cap) && match cap.order {
            Some(order) => ordering(f, order) == by(f, keys),
            None => keys.len() == 0,
        },
    ensures
        ({
            let cap = rule.cap->0;
            let (n, had) = (taken(f.env, cap.n), formal::counted(f.env, cap, h.raised, f.run.now));
            let left = if had < n {
                (n - had) as nat
            } else {
                0
            };
            formal::capped(f, rule, h, now) == if now.len() <= left {
                Ok((plain(now), Seq::empty(), now))
            } else {
                match by_rank(f, keys, now) {
                    Err(stop) => Err(stop),
                    Ok(all) => Ok(cut(all, left, taken(f.env, cap.past))),
                }
            }
        }),
{
    let cap = rule.cap->0;
    assert(by(f, Seq::<means::OrderKey>::empty()).len() == 0) by {
        reveal(by);
    }
    if cap.order is None {
        assert(keys =~= Seq::empty());
        assert(order_stays(by(f, keys)) =~= Seq::empty());
    }
}

} // verus!

/// How many more alerts a cap lets through.
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        are_open(*w.env, cap_opens(Some(cap_of(*cap)))),
    ensures
        match r {
            Ok(r) => forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> ({
                let c = cap_of(*cap);
                let (n, had) = (taken(f.env, c.n), formal::counted(f.env, c, h.raised, f.run.now));
                r == if had < n { n - had } else { 0 }
            }),
            Err(Ended::Lacks(what)) => lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn left_of(w: &Here<'_>, cap: &Cap, past: &Past) -> Result<u64, Ended> {
    proof! { broadcast use lemma_open_both; }
    let n = limit(w.env, &cap.n)?;
    let per = match &cap.per {
        Some(per) => Some(span_above(w.env, per)?),
        None => None,
    };
    let had = match per {
        Some(per) if per > 0 => {
            proof_with! { Ghost(*w), Ghost(rule) }
            let had = counted(past, per, w.times.now);
            had
        }
        _ => 0,
    };
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies had
            == formal::counted(f.env, cap_of(*cap), h.raised, f.run.now) by {
            lemma_counted(f.env, cap_of(*cap), h.raised, f.run.now);
        }
    }
    let had = had as u64;
    Ok(n.saturating_sub(had))
}

verus! {

/// What becomes of alerts in their order, past so many of them.
pub open(crate) spec fn cut(all: Seq<Table>, left: nat, past: PastCap) -> (
    Seq<(Table, bool)>,
    Seq<Table>,
    Seq<Table>,
) {
    let left = if left <= all.len() {
        left as int
    } else {
        all.len() as int
    };
    let kept = plain(all.take(left));
    let rest = all.skip(left);
    match past {
        PastCap::Drop => (kept, Seq::empty(), all.take(left)),
        PastCap::Fold => (kept, rest, all.take(left)),
        PastCap::Rest => (kept.push((rest.flatten(), true)), Seq::empty(), all),
        PastCap::All => (kept.push((all.flatten(), true)), Seq::empty(), all),
    }
}

} // verus!

/// What becomes of alerts in their order, past so many of them, by their
/// numbers.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Seq<Table>>,
        Ghost(many): Ghost<int>,
    requires
        all_below(ranks@, many),
    ensures
        capped_of(all, r) == cut(chosen_of(all, ranks@), left as nat, past_it),
        capped_below(r, many),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "it is no more than a length"
)]
fn shared_out(ranks: Vec<usize>, left: u64, past_it: PastCap) -> Capped {
    proof_decl! { let ghost was = ranks@; }
    let n = if left <= ranks.len() as u64 {
        left as usize
    } else {
        ranks.len()
    };
    let kept = part(&ranks, 0, n);
    let r = match past_it {
        PastCap::Drop => Capped {
            kept,
            more: None,
            waits: Vec::new(),
            known: part(&ranks, 0, n),
        },
        PastCap::Fold => Capped {
            kept,
            more: None,
            waits: part(&ranks, n, ranks.len()),
            known: part(&ranks, 0, n),
        },
        PastCap::Rest => Capped {
            kept,
            more: Some(part(&ranks, n, ranks.len())),
            waits: Vec::new(),
            known: ranks,
        },
        PastCap::All => Capped {
            kept,
            more: Some(part(&ranks, 0, ranks.len())),
            waits: Vec::new(),
            known: ranks,
        },
    };
    proof! {
        let all_ranks = chosen_of(all, was);
        assert(chosen_of(all, r.kept@) =~= all_ranks.take(n as int));
        assert(chosen_of(all, Seq::<usize>::empty()) =~= Seq::empty());
        assert(r.waits@.len() == 0 ==> r.waits@ =~= Seq::<usize>::empty());
        match past_it {
            PastCap::Drop => {
                assert(chosen_of(all, r.known@) =~= all_ranks.take(n as int));
            }
            PastCap::Fold => {
                assert(chosen_of(all, r.known@) =~= all_ranks.take(n as int));
                assert(chosen_of(all, r.waits@) =~= all_ranks.skip(n as int));
            }
            PastCap::Rest => {
                assert(chosen_of(all, r.more->0@) =~= all_ranks.skip(n as int));
            }
            PastCap::All => {
                assert(r.more->0@ =~= r.known@);
            }
        }
    }
    r
}

/// The alerts a cap raises, and those that wait.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(rule): Ghost<means::Alert>,
    requires
        is_home(*w),
        are_open(*w.env, cap_opens(Some(cap_of(*cap)))),
        cap.order matches Some(order) ==> all_held(*w, order_terms(ordering_of(order))),
        rule.cap == Some(cap_of(*cap)),
        all_below(of@, all@.len() as int),
    ensures
        forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) ==> agrees(
            *w,
            to_capped(all_rows_in(all@), r),
            formal::capped(f, rule, h, chosen_of(all_rows_in(all@), of@)),
        ),
        r matches Ok(r) ==> capped_below(r, all@.len() as int),
)]
pub(crate) fn capped(
    w: &Here<'_>,
    cap: &Cap,
    past: &Past,
    all: &Vec<Found>,
    of: &Vec<usize>,
) -> Result<Capped, Ended> {
    proof! { broadcast use lemma_open_both; }
    proof_with! { Ghost(rule) }
    let left = left_of(w, cap, past);
    let left = left?;
    let none: Vec<OrderKey> = Vec::new();
    let keys = match &cap.order {
        Some(order) => {
            proof! { lemma_order(module_of(*w.module), *order); }
            written(w, order)?
        }
        None => {
            proof! {
                // No key is a part of any module.
                reveal(are_parts);
                assert(key_terms(order_of(none)).len() == 0);
                assert(keys_opens(none) =~= Seq::empty()) by {
                    assert(order_of(none).len() == 0);
                }
                lemma_open_none(*w.env);
            }
            &none
        }
    };
    proof_decl! {
        let ghost tables = all_rows_in(all@);
        let ghost now = chosen_of(tables, of@);
    }
    proof! {
        assert(order_of(none).len() == 0);
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies match
            rule.cap->0.order {
            Some(order) => ordering(f, order) == by(f, order_of(*keys)),
            None => order_of(*keys).len() == 0,
        } by {}
    }
    if of.len() as u64 <= left {
        let r = Capped {
            kept: part(of, 0, of.len()),
            more: None,
            waits: Vec::new(),
            known: part(of, 0, of.len()),
        };
        proof! {
            assert(r.kept@ =~= of@);
            assert(r.known@ =~= of@);
            assert(chosen_of(tables, r.waits@) =~= Seq::empty());
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies formal::capped(
                f, rule, h, now) == Ok::<_, opentide_semantics::env::Stop>(capped_of(tables, r)) by {
                lemma_capped(f, rule, h, now, order_of(*keys));
            }
        }
        return Ok(r);
    }
    let ranks = in_rank(w, keys, all, of);
    proof_decl! { let ghost given = to_chosen(tables, ranks); }
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies agrees(
            *w, given, by_rank(f, order_of(*keys), now)) by {
            assert(suits(*w, f));
        }
        if let Err(why) = given {
            assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies agrees(
                *w, to_capped(tables, Err(why)), formal::capped(f, rule, h, now)) by {
                lemma_capped(f, rule, h, now, order_of(*keys));
                assert(agrees(*w, given, by_rank(f, order_of(*keys), now)));
            }
        }
    }
    let ranks = ranks?;
    let past_it = word(w.env, &cap.past)?;
    proof_with! { Ghost(tables), Ghost(all@.len() as int) }
    let r = shared_out(ranks, left, past_it);
    proof! {
        assert forall|f: World, h: History| #[trigger] is_now(*w, *past, f, h, rule) implies formal::capped(
            f, rule, h, now) == Ok::<_, opentide_semantics::env::Stop>(capped_of(tables, r)) by {
            lemma_capped(f, rule, h, now, order_of(*keys));
            assert(agrees(*w, given, by_rank(f, order_of(*keys), now)));
        }
    }
    Ok(r)
}
