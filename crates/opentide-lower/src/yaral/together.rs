//! Which events stand together where some of them may be absent.
//!
//! What is proved: where the events that are there stand together exactly when the filters of each
//! hold and each two of them agree, in each placeholder that both have and in each equality
//! between them ([`stands_there`]), an event that may be absent stands with the others exactly
//! where it does with those that have to be there, whichever others that may be absent are there
//! ([`lemma_told_apart`]). That is `absent_all::told_apart`, which the left joins ask of a query:
//! a placeholder is one of an event that has to be there, and equal keys are equal to each other.
//!
//! [`stands_there`] is the premise that `linked::lemma_linked_rows` and
//! `by_window::lemma_window_rows` have of a query of which each event has to be there, said of
//! picks without some. For a query whose lines each assign a placeholder from a field or compare one
//! field with a literal it is proved (`yaral::partly`), so what is left to ask of such a query is
//! what the lowering made of its lines, that each field that is assigned has a value, and that the
//! filters of the zero values of `match` are right ([`lemma_query_apart`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::Lowering;
use super::absent_all::{
    is_by_itself, is_free, lemma_widened_more, lemma_widened_names, lemma_widened_with, own_too,
    told_apart, widened,
};
use super::chosen::{all_picks, lemma_picks_named, passes_upto};
use super::fed::{Fed, held_by};
use super::joins::{all_lack, none_alone, pivot_of};
use super::lefts::{Lefts, chain_of, first_stands, is_among, may_stand, vars_with};
use super::linked::{
    Chained, Said, agree, agreed, all_told, at_places, given_to, is_first, keys_agree,
    lemma_passes_agreed, may_join,
};
use super::linked::{held_of, placed};
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx as MeansCtx, Picks};
use super::members::{each_holds, member_of, options_of, stands};
use super::ordinary::{
    Made, fed_of, finds_inputs, joins_all, lemma_handed_there, lines_from, made_right,
    ordinary_lines, zeros_right, zeros_there,
};
use super::paired::vars_of;
use super::partly::{given_there, handed_there, lemma_partly};
use super::query::{Events, Window};
use super::stood::{has_lines, plain_query};

verus! {

/// All inputs, first those that have to be there, and their variables.
pub(super) open spec fn all_inputs(e: Lefts) -> Chained {
    e.first + e.given
}

pub(super) open spec fn all_vars(e: Lefts) -> Seq<Text> {
    e.vars + vars_of(e.lasts)
}

/// Whether the filters hold of each event that is there.
pub(super) open spec fn holds_there(
    vars: Seq<Text>,
    hold: spec_fn(Text, Bound) -> bool,
    p: Picks,
) -> bool {
    forall|k: int|
        0 <= k < vars.len() && p.dom().contains(#[trigger] vars[k]) ==> hold(vars[k], p[vars[k]])
}

/// Whether each two events that are there agree: in each placeholder that both have, and in each
/// equality between them.
pub(super) open spec fn agreed_there(
    l: Lowering,
    events: Events,
    chain: Chained,
    vars: Seq<Text>,
    x: Said,
    p: Picks,
) -> bool {
    &&& forall|n: int, a: int, b: int|
        0 <= n < l.placeholders.entries().len() && 0 <= a < chain.len() && 0 <= b < chain.len()
            && #[trigger] given_to(l, chain, n, a) && #[trigger] given_to(l, chain, n, b)
            && p.dom().contains(vars[a]) && p.dom().contains(vars[b]) ==> agree(
            (x.held)(n, a, p[vars[a]]),
            (x.held)(n, b, p[vars[b]]),
        )
    &&& forall|m: int, a: int, b: int|
        0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], chain, a, b)
            && p.dom().contains(vars[a]) && p.dom().contains(vars[b]) ==> agree(
            (x.side)(m, true, p[vars[a]]),
            (x.side)(m, false, p[vars[b]]),
        )
}

/// Whether some events, with or without those of `absent`, stand together exactly where their
/// filters hold and each two of them agree.
pub(super) open spec fn stands_there(
    l: Lowering,
    events: Events,
    e: Lefts,
    x: Said,
    ctx: MeansCtx,
    keep: spec_fn(Text, Source) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
) -> bool {
    let of = options_of(ctx, keep);
    let absent = vars_of(e.lasts);
    forall|p: Picks| #[trigger]
        widened(all_picks(e.vars, of), absent, of, absent.len() as int).contains(p) ==> stands(
            ctx,
            member_of(ctx, p),
        ) == (holds_there(all_vars(e), hold, p) && agreed_there(
            l,
            events,
            all_inputs(e),
            all_vars(e),
            x,
            p,
        ))
}

/// Whether what the lines read of the first inputs and of one that may be absent is what they
/// read of all.
pub(super) open spec fn said_alike(e: Lefts, x: Said) -> bool {
    let n = e.first.len() as int;
    forall|g: int|
        0 <= g < e.lasts.len() ==> (#[trigger] e.said[g]).side == x.side && forall|
            m: int,
            k: int,
            b: Bound,
        |
            0 <= k <= n ==> #[trigger] (e.said[g].held)(m, k, b) == (x.held)(
                m,
                if k < n {
                    k
                } else {
                    n + g
                },
                b,
            )
}

/// What the theorem asks of the joins: none was given a condition, no window is of a pivot, and
/// each input that may be absent is none of the first.
pub(super) open spec fn parts_apart(l: Lowering, window: Option<Window>, e: Lefts) -> bool {
    &&& 0 < e.first.len()
    &&& e.vars.len() == e.first.len()
    &&& e.given.len() == e.lasts.len()
    &&& all_vars(e).no_duplicates()
    &&& window matches Some(has) ==> pivot_of(has.kind) is None
    &&& forall|g: int|
        0 <= g < e.given.len() ==> (#[trigger] e.given[g]).1@.len() == 0 && l.optional@.contains(
            e.given[g].0,
        )
    &&& forall|k: int| 0 <= k < e.first.len() ==> (#[trigger] e.first[k]).1@.len() == 0
}

/// Where an input has a placeholder, one of them is the first that has.
proof fn lemma_some_first(l: Lowering, chain: Chained, n: int, k: int) -> (o: int)
    requires
        0 <= n < l.placeholders.entries().len(),
        0 <= k < chain.len(),
        given_to(l, chain, n, k),
    ensures
        0 <= o <= k,
        is_first(l, chain, n, o),
    decreases k,
{
    if exists|m: int| 0 <= m < k && #[trigger] given_to(l, chain, n, m) {
        let m = choose|m: int| 0 <= m < k && #[trigger] given_to(l, chain, n, m);
        lemma_some_first(l, chain, n, m)
    } else {
        k
    }
}

/// The places of one join among all: of the first inputs, and of one that may be absent.
proof fn lemma_places(l: Lowering, events: Events, e: Lefts, g: int)
    requires
        0 <= g < e.lasts.len(),
        e.given.len() == e.lasts.len(),
        e.vars.len() == e.first.len(),
    ensures
        ({
            let (n, all, chain) = (e.first.len() as int, all_inputs(e), chain_of(e, g));
            let at = |k: int|
                if k < n {
                    k
                } else {
                    n + g
                };
            &&& chain.len() == n + 1
            &&& forall|m: int, k: int|
                0 <= k <= n ==> #[trigger] given_to(l, chain, m, k) == given_to(l, all, m, at(k))
            &&& forall|k: int|
                0 <= k <= n ==> #[trigger] chain[k] == all[at(k)] && vars_with(e, g)[k] == all_vars(
                    e,
                )[at(k)]
        }),
{
    let (n, all, chain) = (e.first.len() as int, all_inputs(e), chain_of(e, g));
    assert(all[n + g] == e.given[g]);
    assert(all_vars(e)[n + g] == e.lasts[g].var);
    assert(chain[n] == e.given[g]);
    assert(vars_with(e, g)[n] == e.lasts[g].var);
    assert forall|k: int| 0 <= k < n implies #[trigger] chain[k] == all[k] && vars_with(e, g)[k]
        == all_vars(e)[k] by {
        assert(chain[k] == e.first[k]);
    }
}

/// An event more stands with the others exactly where it does with those that have to be there.
#[verifier::spinoff_prover]
proof fn lemma_one_more(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    x: Said,
    g: int,
    p: Picks,
    b: Bound,
)
    requires
        first_stands(l, events, e.first),
        parts_apart(l, window, e),
        said_alike(e, x),
        0 <= g < e.lasts.len(),
        !p.dom().contains(e.lasts[g].var),
        forall|k: int| 0 <= k < e.vars.len() ==> p.dom().contains(#[trigger] e.vars[k]),
    ensures
        ({
            let q = p.insert(e.lasts[g].var, b);
            agreed_there(l, events, all_inputs(e), all_vars(e), x, q) == (agreed_there(
                l,
                events,
                all_inputs(e),
                all_vars(e),
                x,
                p,
            ) && may_stand(l, events, window, e, w)(g, q))
        }),
{
    let q = p.insert(e.lasts[g].var, b);
    let (n, all, vars, chain) = (e.first.len() as int, all_inputs(e), all_vars(e), chain_of(e, g));
    let few = vars_with(e, g);
    let last = n + g;
    let names = l.placeholders.entries();
    let y = e.said[g];
    lemma_places(l, events, e, g);
    assert(all[last] == e.given[g]);
    assert(vars[last] == e.lasts[g].var);
    assert(chain[n] == e.given[g]);
    assert(e.given[g].1@.len() == 0);
    assert forall|k: int| 0 <= k < n implies q.dom().contains(vars[k]) && p.dom().contains(vars[k])
        && #[trigger] vars[k] == few[k] && q[vars[k]] == p[vars[k]] by {
        assert(vars[k] == e.vars[k]);
        assert(vars[k] != vars[last]);
        assert(chain[k] == e.first[k]);
    }
    assert(few[n] == vars[last]) by {
        assert(chain[n] == all[last]);
    }
    assert forall|k: int| 0 <= k < vars.len() && k != last implies #[trigger] vars[k]
        != vars[last] by {}
    let whole = agreed_there(l, events, all, vars, x, q);
    let less = agreed_there(l, events, all, vars, x, p);
    let joins = keys_agree(l, events, chain, few, y, n, q);
    assert(may_stand(l, events, window, e, w)(g, q) == joins);
    if whole {
        assert(joins) by {
            assert forall|m: int, k: int|
                0 <= m < names.len() && k < n && #[trigger] is_first(l, chain, m, k) && given_to(
                    l,
                    chain,
                    m,
                    n,
                ) implies agree((y.held)(m, k, q[few[k]]), (y.held)(m, n, q[few[n]])) by {
                assert(given_to(l, chain, m, k));
                assert(given_to(l, all, m, k) && given_to(l, all, m, last));
            }
            assert forall|m: int, a: int, c: int|
                0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], chain, a, c)
                    && (a < n && c == n || a == n && c < n) implies agree(
                (y.side)(m, true, q[few[a]]),
                (y.side)(m, false, q[few[c]]),
            ) by {
                let (d, f) = (
                    if a < n {
                        a
                    } else {
                        last
                    },
                    if c < n {
                        c
                    } else {
                        last
                    },
                );
                assert(chain[a] == all[d] && chain[c] == all[f]);
                assert(at_places(events.pairs@[m], all, d, f));
            }
        }
        assert(less) by {
            assert forall|m: int, a: int, c: int|
                0 <= m < names.len() && 0 <= a < all.len() && 0 <= c < all.len()
                    && #[trigger] given_to(l, all, m, a) && #[trigger] given_to(l, all, m, c)
                    && p.dom().contains(vars[a]) && p.dom().contains(vars[c]) implies agree(
                (x.held)(m, a, p[vars[a]]),
                (x.held)(m, c, p[vars[c]]),
            ) by {
                assert(a != last && c != last);
            }
            assert forall|m: int, a: int, c: int|
                0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], all, a, c)
                    && p.dom().contains(vars[a]) && p.dom().contains(vars[c]) implies agree(
                (x.side)(m, true, p[vars[a]]),
                (x.side)(m, false, p[vars[c]]),
            ) by {
                assert(a != last && c != last);
            }
        }
    }
    if less && joins {
        // the value of the first of those that have to be there
        assert forall|m: int, a: int|
            0 <= m < names.len() && 0 <= a < all.len() && #[trigger] given_to(l, all, m, a)
                && given_to(l, all, m, last) && a != last && p.dom().contains(
                vars[a],
            ) implies agree((x.held)(m, a, p[vars[a]]), (x.held)(m, last, b)) by {
            let k = lemma_first_has(l, events, e, m, last);
            assert(given_to(l, chain, m, k));
            let o = lemma_some_first(l, chain, m, k);
            assert(given_to(l, chain, m, o));
            assert(given_to(l, all, m, o));
            assert(given_to(l, chain, m, n));
            assert(is_first(l, chain, m, o));
            assert(agree((y.held)(m, o, q[few[o]]), (y.held)(m, n, q[few[n]])));
            assert(vars[o] == few[o]);
            assert(agree((x.held)(m, a, p[vars[a]]), (x.held)(m, o, p[vars[o]])));
        }
        assert forall|m: int, a: int, c: int|
            0 <= m < names.len() && 0 <= a < all.len() && 0 <= c < all.len() && #[trigger] given_to(
                l,
                all,
                m,
                a,
            ) && #[trigger] given_to(l, all, m, c) && q.dom().contains(vars[a]) && q.dom().contains(
                vars[c],
            ) implies agree((x.held)(m, a, q[vars[a]]), (x.held)(m, c, q[vars[c]])) by {
            if a != last {
                assert(vars[a] != vars[last]);
            }
            if c != last {
                assert(vars[c] != vars[last]);
            }
        }
        assert forall|m: int, a: int, c: int|
            0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], all, a, c)
                && q.dom().contains(vars[a]) && q.dom().contains(vars[c]) implies agree(
            (x.side)(m, true, q[vars[a]]),
            (x.side)(m, false, q[vars[c]]),
        ) by {
            let pair = events.pairs@[m];
            if a == last {
                assert(l.optional@.contains(pair.left));
                if c >= n {
                    assert(all[c] == e.given[c - n]);
                    assert(l.optional@.contains(pair.right));
                }
                assert(chain[c] == all[c]);
                assert(at_places(pair, chain, n, c));
                assert(vars[c] == few[c]);
            } else if c == last {
                assert(l.optional@.contains(pair.right));
                if a >= n {
                    assert(all[a] == e.given[a - n]);
                    assert(l.optional@.contains(pair.left));
                }
                assert(chain[a] == all[a]);
                assert(at_places(pair, chain, a, n));
                assert(vars[a] == few[a]);
            } else {
                assert(vars[a] != vars[last] && vars[c] != vars[last]);
            }
        }
    }
}

/// A placeholder of some input is one of an input that has to be there.
proof fn lemma_first_has(l: Lowering, events: Events, e: Lefts, m: int, a: int) -> (k: int)
    requires
        first_stands(l, events, e.first),
        0 <= m < l.placeholders.entries().len(),
        0 <= a < all_inputs(e).len(),
        given_to(l, all_inputs(e), m, a),
    ensures
        0 <= k < e.first.len(),
        given_to(l, all_inputs(e), m, k),
{
    let found = l.placeholders.entries()[m].1;
    assert(super::joins::kept_well(found));
    assert(found.inputs@.to_set().contains(all_inputs(e)[a].0));
    assert(!all_lack(l, found));
    let j = choose|j: int|
        0 <= j < found.inputs@.len() && !l.optional@.contains(#[trigger] found.inputs@[j]);
    let i = found.inputs@[j];
    assert(l.placeholders.entries()[m].1.inputs@.contains(i));
    assert(is_among(e.first, i));
    let k = choose|k: int| 0 <= k < e.first.len() && (#[trigger] e.first[k]).0 == i;
    assert(all_inputs(e)[k] == e.first[k]);
    assert(found.inputs@.to_set().contains(i));
    k
}

/// The events that have to be there agree where the joins let them through.
#[verifier::spinoff_prover]
proof fn lemma_first_agreed(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    p: Picks,
)
    requires
        parts_apart(l, window, e),
        all_told(l, events, window, e.first, e.vars, w, s, own, x),
        p.dom() == e.vars.to_set(),
    ensures
        passes_upto(
            e.vars,
            may_join(l, events, window, e.first, e.vars, w, x),
            e.first.len() as int,
        )(p) == agreed_there(l, events, all_inputs(e), all_vars(e), x, p),
{
    lemma_passes_agreed(l, events, window, e.first, e.vars, w, s, own, x, p);
    let (n, all, vars) = (e.first.len() as int, all_inputs(e), all_vars(e));
    assert forall|k: int| 0 <= k < vars.len() implies p.dom().contains(#[trigger] vars[k]) == (k
        < n) by {
        if k < n {
            assert(vars[k] == e.vars[k]);
            assert(e.vars.to_set().contains(e.vars[k]));
        } else if p.dom().contains(vars[k]) {
            assert(e.vars.contains(vars[k]));
            let j = e.vars.index_of(vars[k]);
            assert(vars[j] == vars[k]);
        }
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] all[k] == e.first[k] && vars[k]
        == e.vars[k] by {}
    assert forall|m: int, k: int| 0 <= k < n implies #[trigger] given_to(l, e.first, m, k)
        == given_to(l, all, m, k) by {
        assert(all[k] == e.first[k]);
    }
    let first = agreed(l, events, window, e.first, e.vars, w, x, p);
    let there = agreed_there(l, events, all, vars, x, p);
    if first {
        assert forall|m: int, a: int, c: int|
            0 <= m < l.placeholders.entries().len() && 0 <= a < all.len() && 0 <= c < all.len()
                && #[trigger] given_to(l, all, m, a) && #[trigger] given_to(l, all, m, c)
                && p.dom().contains(vars[a]) && p.dom().contains(vars[c]) implies agree(
            (x.held)(m, a, p[vars[a]]),
            (x.held)(m, c, p[vars[c]]),
        ) by {
            assert(a < n && c < n);
            assert(given_to(l, e.first, m, a) && given_to(l, e.first, m, c));
        }
        assert forall|m: int, a: int, c: int|
            0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], all, a, c)
                && p.dom().contains(vars[a]) && p.dom().contains(vars[c]) implies agree(
            (x.side)(m, true, p[vars[a]]),
            (x.side)(m, false, p[vars[c]]),
        ) by {
            assert(a < n && c < n);
            assert(at_places(events.pairs@[m], e.first, a, c));
        }
    }
    if there {
        assert forall|m: int, a: int, c: int|
            0 <= m < l.placeholders.entries().len() && 0 <= a < n && 0 <= c < n
                && #[trigger] given_to(l, e.first, m, a) && #[trigger] given_to(
                l,
                e.first,
                m,
                c,
            ) implies agree((x.held)(m, a, p[e.vars[a]]), (x.held)(m, c, p[e.vars[c]])) by {
            assert(given_to(l, all, m, a) && given_to(l, all, m, c));
            assert(vars[a] == e.vars[a] && vars[c] == e.vars[c]);
        }
        assert forall|m: int, a: int, c: int|
            0 <= m < events.pairs@.len() && #[trigger] at_places(
                events.pairs@[m],
                e.first,
                a,
                c,
            ) implies agree((x.side)(m, true, p[e.vars[a]]), (x.side)(m, false, p[e.vars[c]])) by {
            assert(all[a] == e.first[a] && all[c] == e.first[c]);
            assert(at_places(events.pairs@[m], all, a, c));
            assert(vars[a] == e.vars[a] && vars[c] == e.vars[c]);
        }
        assert forall|i: int, g: int| 0 < i < n && 0 <= g < e.first[i].1@.len() implies #[trigger] (
        x.wheres)(i, g, super::chosen::narrowed(p, e.vars, i + 1)) by {
            assert(e.first[i].1@.len() == 0);
        }
    }
}

/// Whether an event may stand beside those that have to be there is read of those alone.
#[verifier::spinoff_prover]
proof fn lemma_reads_first(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    g: int,
    p: Picks,
    q: Picks,
)
    requires
        parts_apart(l, window, e),
        0 <= g < e.lasts.len(),
        p[e.lasts[g].var] == q[e.lasts[g].var],
        forall|k: int| 0 <= k < e.vars.len() ==> p[#[trigger] e.vars[k]] == q[e.vars[k]],
    ensures
        may_stand(l, events, window, e, w)(g, p) ==> may_stand(l, events, window, e, w)(g, q),
{
    let (n, chain, few) = (e.first.len() as int, chain_of(e, g), vars_with(e, g));
    assert(chain[n] == e.given[g]);
    assert(few[n] == e.lasts[g].var);
    assert forall|k: int| 0 <= k <= n implies p[#[trigger] few[k]] == q[few[k]] by {
        if k < n {
            assert(few[k] == e.vars[k]);
        }
    }
    let y = e.said[g];
    if keys_agree(l, events, chain, few, y, n, p) {
        assert forall|m: int, k: int|
            0 <= m < l.placeholders.entries().len() && k < n && #[trigger] is_first(l, chain, m, k)
                && given_to(l, chain, m, n) implies agree(
            (y.held)(m, k, q[few[k]]),
            (y.held)(m, n, q[few[n]]),
        ) by {
            assert(p[few[k]] == q[few[k]] && p[few[n]] == q[few[n]]);
        }
        assert forall|m: int, a: int, b: int|
            0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], chain, a, b) && (
            a < n && b == n || a == n && b < n) implies agree(
            (y.side)(m, true, q[few[a]]),
            (y.side)(m, false, q[few[b]]),
        ) by {
            assert(p[few[a]] == q[few[a]] && p[few[b]] == q[few[b]]);
        }
        assert(keys_agree(l, events, chain, few, y, n, q));
    }
}

/// The events of a query may be told of one by one: those that have to be there stand together
/// where their joins let them through, and each that may be absent stands with them, whichever
/// others do, where its own filters and its left join do.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_told_apart(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    ctx: MeansCtx,
    keep: spec_fn(Text, Source) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
)
    requires
        first_stands(l, events, e.first),
        parts_apart(l, window, e),
        said_alike(e, x),
        all_told(l, events, window, e.first, e.vars, w, s, own, x),
        stands_there(l, events, e, x, ctx, keep, hold),
    ensures
        told_apart(
            ctx,
            keep,
            e.vars,
            vars_of(e.lasts),
            hold,
            may_join(l, events, window, e.first, e.vars, w, x),
            may_stand(l, events, window, e, w),
        ),
{
    hide(stands);
    hide(may_stand);
    hide(agreed_there);
    hide(all_told);
    hide(first_stands);
    let of = options_of(ctx, keep);
    let absent = vars_of(e.lasts);
    let (n, c) = (e.first.len() as int, absent.len() as int);
    let base = all_picks(e.vars, of);
    let all = widened(base, absent, of, c);
    let (vars, chain) = (all_vars(e), all_inputs(e));
    let with = may_stand(l, events, window, e, w);
    let meets = may_join(l, events, window, e.first, e.vars, w, x);
    assert forall|g: int| 0 <= g < c implies #[trigger] absent[g] == vars[n + g] && absent[g]
        == e.lasts[g].var by {}
    assert forall|k: int| 0 <= k < n implies #[trigger] e.vars[k] == vars[k] by {}
    assert forall|i: int| 0 <= i < base.len() implies (#[trigger] base[i]).dom()
        == e.vars.to_set() by {
        lemma_picks_named(e.vars, of, i);
    }
    assert forall|i: int| 0 <= i < c implies !e.vars.to_set().contains(#[trigger] absent[i]) by {
        if e.vars.contains(absent[i]) {
            let j = e.vars.index_of(absent[i]);
            assert(vars[j] == vars[n + i]);
        }
    }
    assert(absent.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < c && 0 <= j < c && i != j implies absent[i]
            != absent[j] by {
            assert(vars[n + i] != vars[n + j]);
        }
    }
    assert forall|p: Picks| #[trigger] base.contains(p) implies (each_holds(e.vars, hold)(p)
        && passes_upto(e.vars, meets, e.vars.len() as int)(p)) == stands(
        ctx,
        member_of(ctx, p),
    ) by {
        lemma_widened_more(base, absent, of, 0, c, p);
        let i = choose|i: int| 0 <= i < base.len() && base[i] == p;
        lemma_picks_named(e.vars, of, i);
        lemma_first_agreed(l, events, window, e, w, s, own, x, p);
        assert(each_holds(e.vars, hold)(p) == holds_there(vars, hold, p)) by {
            if each_holds(e.vars, hold)(p) {
                assert forall|k: int|
                    0 <= k < vars.len() && p.dom().contains(#[trigger] vars[k]) implies hold(
                    vars[k],
                    p[vars[k]],
                ) by {
                    assert(e.vars.contains(vars[k]));
                    let j = e.vars.index_of(vars[k]);
                    assert(e.vars[j] == vars[k]);
                }
            }
            if holds_there(vars, hold, p) {
                assert forall|k: int| 0 <= k < e.vars.len() implies hold(
                    #[trigger] e.vars[k],
                    p[e.vars[k]],
                ) by {
                    assert(e.vars.to_set().contains(e.vars[k]));
                    assert(vars[k] == e.vars[k]);
                }
            }
        }
    }
    let good = |p: Picks| stands(ctx, member_of(ctx, p));
    let too = own_too(absent, hold, with);
    assert(is_free(all, absent, of, good, too)) by {
        assert forall|p: Picks, i: int, k: int|
            #![trigger all.contains(p), of(absent[i])[k]]
            all.contains(p) && 0 <= i < absent.len() && !p.dom().contains(absent[i]) && 0 <= k < of(
                absent[i],
            ).len() implies good(p.insert(absent[i], of(absent[i])[k])) == (good(p) && too(
            i,
            p.insert(absent[i], of(absent[i])[k]),
        )) by {
            let b = of(absent[i])[k];
            let q = p.insert(absent[i], b);
            lemma_widened_names(base, e.vars.to_set(), absent, of, c, p);
            assert forall|h: int| 0 <= h < e.vars.len() implies p.dom().contains(
                #[trigger] e.vars[h],
            ) by {
                assert(e.vars.to_set().contains(e.vars[h]));
            }
            lemma_widened_with(base, absent, of, c, p, i, k);
            lemma_one_more(l, events, window, e, w, x, i, p, b);
            assert(holds_there(vars, hold, q) == (holds_there(vars, hold, p) && hold(absent[i], b)))
                by {
                let last = n + i;
                assert(vars[last] == absent[i]);
                if holds_there(vars, hold, q) {
                    assert(q.dom().contains(vars[last]));
                    assert forall|j: int|
                        0 <= j < vars.len() && p.dom().contains(#[trigger] vars[j]) implies hold(
                        vars[j],
                        p[vars[j]],
                    ) by {
                        assert(q.dom().contains(vars[j]));
                        assert(q[vars[j]] == p[vars[j]]);
                    }
                }
            }
        }
    }
    assert(is_by_itself(all, absent, of, too)) by {
        assert forall|p: Picks, i: int, k: int, j: int, m: int|
            #![trigger all.contains(p), of(absent[i])[k], of(absent[j])[m]]
            all.contains(p) && 0 <= i < absent.len() && 0 <= j < absent.len() && i != j
                && !p.dom().contains(absent[i]) && !p.dom().contains(absent[j]) && 0 <= k < of(
                absent[i],
            ).len() && 0 <= m < of(absent[j]).len() implies too(
            i,
            p.insert(absent[j], of(absent[j])[m]).insert(absent[i], of(absent[i])[k]),
        ) == too(i, p.insert(absent[i], of(absent[i])[k])) by {
            let q = p.insert(absent[i], of(absent[i])[k]);
            let r = p.insert(absent[j], of(absent[j])[m]).insert(absent[i], of(absent[i])[k]);
            assert forall|h: int| 0 <= h < e.vars.len() implies q[#[trigger] e.vars[h]]
                == r[e.vars[h]] by {
                assert(vars[h] == e.vars[h]);
                assert(vars[h] != vars[n + i] && vars[h] != vars[n + j]);
            }
            lemma_reads_first(l, events, window, e, w, i, q, r);
            lemma_reads_first(l, events, window, e, w, i, r, q);
        }
    }
}

/// What the left joins ask of a query whose lines each assign a placeholder from a field or
/// compare one field with a literal, from what the lowering made of the lines.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_query_apart(
    m: Made,
    ctx: MeansCtx,
    keep: spec_fn(Text, Source) -> bool,
    l: Lowering,
    window: Option<Window>,
    e: Lefts,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, all_inputs(e), all_vars(e), feds),
        zeros_right(m, ctx, all_inputs(e), all_vars(e), feds, zeros),
        zeros_there(m, ctx, all_inputs(e), all_vars(e), feds, zeros, e.first.len() as int),
        x.held == held_of(l, feds),
        first_stands(l, m.last, e.first),
        parts_apart(l, window, e),
        said_alike(e, x),
        all_told(l, m.last, window, e.first, e.vars, w, s, own, x),
        forall|p: Picks| #[trigger]
            widened(
                all_picks(e.vars, options_of(ctx, keep)),
                vars_of(e.lasts),
                options_of(ctx, keep),
                e.lasts.len() as int,
            ).contains(p) ==> given_there(ctx, p),
    ensures
        told_apart(
            ctx,
            keep,
            e.vars,
            vars_of(e.lasts),
            held_by(all_vars(e), feds),
            may_join(l, m.last, window, e.first, e.vars, w, x),
            may_stand(l, m.last, window, e, w),
        ),
{
    hide(made_right);
    hide(plain_query);
    hide(ordinary_lines);
    hide(finds_inputs);
    hide(zeros_right);
    hide(zeros_there);
    hide(given_there);
    hide(stands);
    hide(agreed_there);
    hide(holds_there);
    hide(all_told);
    hide(first_stands);
    hide(has_lines);
    hide(handed_there);
    hide(held_of);
    hide(told_apart);
    hide(fed_of);
    hide(placed);
    hide(lines_from);
    let of = options_of(ctx, keep);
    let absent = vars_of(e.lasts);
    let (chain, vars) = (all_inputs(e), all_vars(e));
    let n = e.first.len() as int;
    let hold = held_by(vars, feds);
    let base = all_picks(e.vars, of);
    let lines = lines_from(m, l, chain, zeros);
    assert forall|i: int| 0 <= i < base.len() implies (#[trigger] base[i]).dom()
        == e.vars.to_set() by {
        lemma_picks_named(e.vars, of, i);
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] vars[i] == e.vars[i] by {}
    assert forall|i: int| 0 <= i < absent.len() implies !e.vars.to_set().contains(
        #[trigger] absent[i],
    ) by {
        assert(vars[n + i] == absent[i]);
        if e.vars.contains(absent[i]) {
            let j = e.vars.index_of(absent[i]);
            assert(vars[j] == vars[n + i]);
        }
    }
    assert(absent.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < absent.len() && 0 <= j < absent.len() && i != j implies absent[i]
            != absent[j] by {
            assert(vars[n + i] == absent[i] && vars[n + j] == absent[j]);
        }
    }
    assert(stands_there(l, m.last, e, x, ctx, keep, hold)) by {
        assert forall|p: Picks| #[trigger]
            widened(base, absent, of, absent.len() as int).contains(p) implies stands(
            ctx,
            member_of(ctx, p),
        ) == (holds_there(vars, hold, p) && agreed_there(l, m.last, chain, vars, x, p)) by {
            lemma_widened_names(base, e.vars.to_set(), absent, of, absent.len() as int, p);
            assert forall|a: int| 0 <= a < n implies p.contains_key(#[trigger] vars[a]) by {
                assert(e.vars.to_set().contains(e.vars[a]));
            }
            assert(p.contains_key(vars[0]));
            assert(given_there(ctx, p));
            lemma_handed_there(m, ctx, l, chain, vars, feds, zeros, n, x, p);
            lemma_partly(l, m.last, ctx, chain, vars, feds, x, lines, p);
        }
    }
    lemma_told_apart(l, m.last, window, e, w, s, own, x, ctx, keep, hold);
}

} // verus!
