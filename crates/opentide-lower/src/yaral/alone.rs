//! The joined rows of a query of which some events may be absent, by the plans of its inputs and
//! the lines of `events`.
//!
//! What is proved, where the events that may be absent are not tested against each other
//! (`apart::joins_apart`): the joins that the lowering wrote are the left joins of `yaral::lefts`
//! over the joins of those that have to be there ([`lemma_made_lefts`]), so the rows are the
//! members of `stages::events::joined`, each once, with no premise about what a key, a test or a
//! left join holds ([`lemma_alone_rows`]).
//!
//! What is asked is what `linked` and `ordinary` ask of a query of which each event has to be
//! there ([`asks_alone`]), and that the lowering takes for absent what the meaning does
//! (`lacked::names_all`), which `exists::find_optional` does not prove.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::Query;
use vstd::prelude::*;

use super::Lowering;
use super::absent::Chain;
use super::absent_all::{gives_inside, lemma_several_inside};
use super::absent_all::{
    left_joint, left_spine, lefts_told, lemma_several_rows, row_of_several, told_apart, widened,
};
use super::apart::{UpApart, are_chains, is_up_apart, parted};
use super::by_window::{
    all_panes, all_start, each_is, inputs_inside, lemma_all_inside, lemma_links_inside,
    lemma_one_told, lemma_pane_start, lemma_reached_joint, lemma_spine_inside, lemma_start_picked,
    lemma_start_whole, lemma_told_shape, one_pane, paned_right, reached,
};
use super::carried::above;
use super::chosen::all_picks;
use super::chosen::{chosen, lemma_filter_same};
use super::fed::{Fed, fed_right, feeds, held_by, lemma_inputs_told, own_of_feds};
use super::joins::joined_as;
use super::joins::{
    Apart, events_at, inputs_of, is_last, is_order, joined_apart_as, link_to, taken_at,
};
use super::lacked::{lemma_apart_vars, lemma_parted, names_all};
use super::lefts::{
    Lefts, all_lefts_told, are_lefts, before_it, chain_of, first_stands, inputs_stand, is_among,
    lemma_lefts_read, lemma_lefts_told, may_stand, rows_with,
};
use super::lefts::{
    all_started, is_within, lemma_last_gives, lemma_lefts_inside, lemma_start_first, starts_at,
    starts_first, vars_with, zeros_told,
};
use super::linked::{
    Said, all_told, held_of, lemma_links_read, lemma_links_told, may_join, starts_told,
};
use super::linked::{input_at, lemma_told_less, link_read};
use super::matched::matched;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx, Picks, joined};
use super::meaning::stages::groups::{Span, keeps, spans_of};
use super::meaning::stages::reads::variables;
use super::members::{options_of, sifted_of};
use super::ordinary::{
    Made, finds_inputs, joins_all, made_right, ordinary_lines, zeros_right, zeros_there,
};
use super::paired::{Link, inputs_told, joint, links_told, spine, vars_of};
use super::partly::given_there;
use super::query::{Events, Window};
use super::spans::Lie;
use super::stood::plain_query;
use super::together::{all_inputs, all_vars, lemma_query_apart, parts_apart, said_alike};
use super::whole::Whole;
use super::windowed::{any_row, clocked, feeds_paned, in_pane, paned_row, starts_some};
use crate::made::says_plan;
use crate::told::rows::within;
use opentide_semantics::value::value_at;
use opentide_yaral::reading::Window as Matched;

verus! {

/// The joins that were made, as `yaral::lefts` has them.
pub(super) open spec fn lefts_of(joins: Seq<Vec<Chain>>, apart: Apart, said: Seq<Said>) -> Lefts {
    Lefts {
        first: joins[0]@[0]@,
        vars: vars_of(apart.links),
        given: Seq::new((joins.len() - 1) as nat, |g: int| joins[g + 1]@[0]@[0]),
        lasts: apart.lasts,
        ones: apart.ones,
        said,
    }
}

/// The inputs before one that may be absent are those of the joins before its own.
proof fn lemma_taken_before(joins: Seq<Vec<Chain>>, apart: Apart, said: Seq<Said>, g: int)
    requires
        0 <= g < joins.len(),
        forall|k: int| 1 <= k < joins.len() ==> (#[trigger] joins[k])@[0]@.len() == 1,
    ensures
        taken_at(joins, g + 1) == before_it(lefts_of(joins, apart, said), g),
    decreases g,
{
    let e = lefts_of(joins, apart, said);
    if g > 0 {
        lemma_taken_before(joins, apart, said, g - 1);
        let more = inputs_of(joins[g]@[0]@, joins[g]@[0]@.len() as int);
        assert(e.given[g - 1] == joins[g]@[0]@[0]);
        assert(more =~= seq![e.given[g - 1].0]);
        assert(inputs_of(e.given, g) =~= inputs_of(e.given, g - 1) + more);
        assert(before_it(e, g) =~= before_it(e, g - 1) + more);
    } else {
        assert(taken_at(joins, 0) =~= Seq::empty());
        assert(inputs_of(e.given, 0) =~= Seq::empty());
        assert(before_it(e, 0) =~= taken_at(joins, 1));
    }
}

/// The joins that the lowering wrote are those of `yaral::lefts`: first the inputs that have to
/// be there, and behind them each that may be absent.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_made_lefts(
    l: Lowering,
    last: Events,
    query: Query,
    window: Option<Window>,
    order: Seq<usize>,
    joins: Seq<Vec<Chain>>,
    j: opentide_semantics::json::Json,
    apart: Apart,
    said: Seq<Said>,
)
    requires
        names_all(l, query),
        is_order(order, l.inputs@.len() as int),
        are_chains(joins, parted(l, order, false), parted(l, order, true)),
        joined_apart_as(l, last, window, joins, j, apart),
        joins[0]@[0]@.len() > 0,
        window matches Some(has) ==> super::joins::pivot_of(has.kind) is None,
    ensures
        are_lefts(l, last, window, lefts_of(joins, apart, said)),
        parts_apart(l, window, lefts_of(joins, apart, said)),
        forall|i: usize|
            i < l.inputs@.len() && !#[trigger] l.optional@.contains(i) ==> is_among(
                joins[0]@[0]@,
                i,
            ),
        all_vars(lefts_of(joins, apart, said)).to_set() == variables(query).to_set(),
        apart.links.len() == joins[0]@[0]@.len(),
{
    hide(spine);
    hide(left_spine);
    hide(variables);
    hide(names_all);
    hide(super::joins::keys_said);
    hide(super::joins::tests_said);
    hide(super::joins::plan_of);
    let e = lefts_of(joins, apart, said);
    let (there, absent) = (parted(l, order, false), parted(l, order, true));
    lemma_parted(l, order, false);
    lemma_parted(l, order, true);
    lemma_apart_vars(l, last, query, window, order, joins, j, apart);
    assert forall|i: usize|
        i < l.inputs@.len() && !#[trigger] l.optional@.contains(i) implies is_among(
        joins[0]@[0]@,
        i,
    ) by {
        assert(there.contains(i));
        let k = there.index_of(i);
        assert(joins[0]@[0]@[k].0 == there[k]);
    }
    assert forall|g: int| 0 <= g < e.lasts.len() implies {
        let (input, given) = #[trigger] e.given[g];
        &&& given@.len() == 0
        &&& e.ones[g] == l.inputs@[input as int]
        &&& link_to(l, last, window, input, given@, before_it(e, g), e.lasts[g])
        &&& l.optional@.contains(input)
    } by {
        assert(is_last(l, last, window, joins, g, apart.lasts[g], apart.ones[g]));
        assert(e.given[g] == joins[g + 1]@[0]@[0]);
        assert(joins[g + 1]@[0]@[0].0 == absent[g]);
        assert(absent.contains(absent[g]));
        lemma_taken_before(joins, apart, said, g);
    }
    let (some, others) = (vars_of(apart.links), vars_of(apart.lasts));
    assert(all_vars(e) == some + others);
    assert(all_vars(e).no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < all_vars(e).len() && 0 <= b < all_vars(e).len() && a != b implies all_vars(
            e,
        )[a] != all_vars(e)[b] by {
            let (n, all) = (some.len() as int, all_vars(e));
            if a < n && b >= n {
                assert(some.to_set().contains(some[a]) && others.to_set().contains(others[b - n]));
            }
            if b < n && a >= n {
                assert(some.to_set().contains(some[b]) && others.to_set().contains(others[a - n]));
            }
        }
    }
    assert(all_vars(e).to_set() =~= some.to_set().union(others.to_set())) by {
        assert forall|x: Text|
            some.to_set().union(others.to_set()).contains(x) implies #[trigger] all_vars(
            e,
        ).to_set().contains(x) by {
            if some.contains(x) {
                let k = some.index_of(x);
                assert(all_vars(e)[k] == x);
            } else {
                let k = others.index_of(x);
                assert(all_vars(e)[some.len() + k] == x);
            }
        }
    }
}

/// What is asked of a query and of its inputs, as of one of which each event has to be there:
/// that each line assigns a placeholder from a field or compares one with a literal, that the
/// lowering made the joins' columns and filters of them, and what the joins read of each row.
pub(super) open spec fn asks_alone(
    m: Made,
    l: Lowering,
    window: Option<Window>,
    e: Lefts,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    zero: spec_fn(int, int) -> Value,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
) -> bool {
    let n = e.first.len() as int;
    &&& made_right(m, ctx.query)
    &&& plain_query(ctx)
    &&& ordinary_lines(ctx.query)
    &&& finds_inputs(m.was, ctx.query)
    &&& joins_all(m, ctx, l, all_inputs(e), all_vars(e), feds)
    &&& zeros_right(m, ctx, all_inputs(e), all_vars(e), feds, zeros)
    &&& zeros_there(m, ctx, all_inputs(e), all_vars(e), feds, zeros, n)
    &&& x.held == held_of(l, feds)
    &&& inputs_stand(l, m.last)
    &&& exists|k: int| 0 <= k < n && events_at(l, (#[trigger] e.first[k]).0 as int)
    &&& said_alike(e, x)
    &&& all_told(l, m.last, window, e.first, e.vars, w, s, own, x)
    &&& all_lefts_told(l, m.last, window, e, w, s, own, theirs)
    &&& zeros_told(w, e, zero)
    &&& all_given_there(ctx, keep, e)
}

/// Whether each choice of events that is kept has a value for what the joins ask.
pub(super) open spec fn all_given_there(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    e: Lefts,
) -> bool {
    let of = options_of(ctx, keep);
    forall|p: Picks| #[trigger]
        widened(all_picks(e.vars, of), vars_of(e.lasts), of, e.lasts.len() as int).contains(p)
            ==> given_there(ctx, p)
}

/// The rows of the inputs that may be absent, behind `n` others.
pub(super) open spec fn last_of_feds(feds: Seq<Fed>, n: int) -> spec_fn(int, Tuple, Bound) -> bool {
    |g: int, u: Tuple, b: Bound| own_of_feds(feds)(n + g, u, b)
}

/// The inputs of both kinds of joins give the rows of their variables' events.
#[verifier::spinoff_prover]
proof fn lemma_parts_told(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    links: Seq<Link>,
    lasts: Seq<Link>,
    s: Scope,
    feds: Seq<Fed>,
)
    requires
        feds.len() == links.len() + lasts.len(),
        vars_of(links + lasts).no_duplicates(),
        forall|i: int|
            0 <= i < feds.len() ==> feeds(#[trigger] feds[i], (links + lasts)[i].plan) && fed_right(
                ctx,
                keep,
                (links + lasts)[i].var,
                feds[i],
            ) && feds[i].reads.world == w && feds[i].reads.at == s,
    ensures
        ({
            let gives = sifted_of(
                options_of(ctx, keep),
                held_by(vars_of(links) + vars_of(lasts), feds),
            );
            &&& inputs_told(w, links, s, gives, own_of_feds(feds))
            &&& inputs_told(w, lasts, s, gives, last_of_feds(feds, links.len() as int))
        }),
{
    hide(feeds);
    hide(fed_right);
    hide(matched);
    hide(own_of_feds);
    hide(sifted_of);
    hide(held_by);
    let every = links + lasts;
    let n = links.len() as int;
    let own = own_of_feds(feds);
    let theirs = last_of_feds(feds, n);
    let gives = sifted_of(options_of(ctx, keep), held_by(vars_of(links) + vars_of(lasts), feds));
    assert(vars_of(every) =~= vars_of(links) + vars_of(lasts));
    lemma_inputs_told(ctx, keep, w, every, s, feds);
    assert forall|i: int, q: means::Plan, here: Scope|
        #![trigger links[i], table(w, q, here)]
        0 <= i < links.len() && says_plan(links[i].plan, q) && within(here, s) implies (table(
        w,
        q,
        here,
    ) matches Ok(rows) ==> matched(
        rows,
        gives(links[i].var),
        |u: Tuple, b: Bound| own(i, u, b),
    )) by {
        assert(every[i] == links[i]);
    }
    assert forall|i: int, q: means::Plan, here: Scope|
        #![trigger lasts[i], table(w, q, here)]
        0 <= i < lasts.len() && says_plan(lasts[i].plan, q) && within(here, s) implies (table(
        w,
        q,
        here,
    ) matches Ok(rows) ==> matched(
        rows,
        gives(lasts[i].var),
        |u: Tuple, b: Bound| theirs(i, u, b),
    )) by {
        assert(every[n + i] == lasts[i]);
        assert((|u: Tuple, b: Bound| theirs(i, u, b)) =~= (|u: Tuple, b: Bound| own(n + i, u, b)));
    }
}

/// What the joins of such a query are read as: those of the events that have to be there, and the
/// left joins over them.
#[verifier::spinoff_prover]
proof fn lemma_up_read(
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: Events,
    query: Query,
    window: Option<Window>,
    grouped: bool,
    said: Seq<Said>,
    p: means::Plan,
)
    requires
        is_up_apart(of, up, l, events, query, window, grouped),
        names_all(l, query),
        inputs_stand(l, up.last),
        exists|k: int|
            0 <= k < up.joins[0]@[0]@.len() && events_at(
                l,
                (#[trigger] up.joins[0]@[0]@[k]).0 as int,
            ),
        window matches Some(has) ==> super::joins::pivot_of(has.kind) is None,
        says_plan(up.j, p),
    ensures
        up.apart.links.len() > 0,
        up.apart.links.len() == up.joins[0]@[0]@.len(),
        vars_of(up.apart.links).no_duplicates(),
        vars_of(up.apart.lasts).no_duplicates(),
        vars_of(up.apart.links).to_set().disjoint(vars_of(up.apart.lasts).to_set()),
        variables(query).to_set() == vars_of(up.apart.links).to_set().union(
            vars_of(up.apart.lasts).to_set(),
        ),
        may_lack(query) == vars_of(up.apart.lasts).to_set(),
        spine(up.apart.first, up.apart.links, up.apart.links.len() as int),
        left_spine(
            up.j,
            up.apart.first,
            up.apart.lasts,
            up.apart.ones,
            up.apart.lasts.len() as int,
        ),
        are_lefts(l, up.last, window, lefts_of(up.joins, up.apart, said)),
        parts_apart(l, window, lefts_of(up.joins, up.apart, said)),
        first_stands(l, up.last, up.joins[0]@[0]@),
        all_vars(lefts_of(up.joins, up.apart, said)).to_set() == variables(query).to_set(),
        all_vars(lefts_of(up.joins, up.apart, said)).no_duplicates(),
        vars_of(up.apart.links + up.apart.lasts) == all_vars(lefts_of(up.joins, up.apart, said)),
        joined_as(l, up.last, window, up.joins[0]@[0]@, up.apart.links),
        forall|i: int| 0 < i < up.apart.links.len() ==> link_read(#[trigger] up.apart.links[i]),
        forall|g: int| 0 <= g < up.apart.lasts.len() ==> link_read(#[trigger] up.apart.lasts[g]),
{
    let (links, lasts) = (up.apart.links, up.apart.lasts);
    lemma_apart_vars(l, up.last, query, window, up.order, up.joins, up.j, up.apart);
    lemma_made_lefts(l, up.last, query, window, up.order, up.joins, up.j, up.apart, said);
    let e = lefts_of(up.joins, up.apart, said);
    assert(vars_of(links + lasts) =~= all_vars(e));
    assert(all_vars(e).no_duplicates());
    let base = lemma_lefts_read(up.j, p, up.apart.first, lasts, up.apart.ones, lasts.len() as int);
    lemma_links_read(up.apart.first, base, links, links.len() as int);
}

/// What the joins ask of some events is apart for the two kinds of joins.
#[verifier::spinoff_prover]
proof fn lemma_asks_apart(
    m: Made,
    l: Lowering,
    window: Option<Window>,
    e: Lefts,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    zero: spec_fn(int, int) -> Value,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
)
    requires
        asks_alone(m, l, window, e, feds, zeros, zero, w, s, own, theirs, x, ctx, keep),
        first_stands(l, m.last, e.first),
        parts_apart(l, window, e),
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
        forall|q: Picks| #[trigger] may_join(l, m.last, window, e.first, e.vars, w, x)(0, q),
{
    lemma_query_apart(m, ctx, keep, l, window, e, feds, zeros, w, s, own, x);
    assert forall|q: Picks| #[trigger]
        may_join(l, m.last, window, e.first, e.vars, w, x)(0, q) by {}
}

/// What the joins ask of each row, where no window is over the events.
#[verifier::spinoff_prover]
proof fn lemma_asks_told(
    m: Made,
    l: Lowering,
    e: Lefts,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    zero: spec_fn(int, int) -> Value,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
)
    requires
        asks_alone(m, l, None, e, feds, zeros, zero, w, s, own, theirs, x, ctx, keep),
        first_stands(l, m.last, e.first),
        are_lefts(l, m.last, None, e),
        e.vars == vars_of(links),
        joined_as(l, m.last, None, e.first, links),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
        forall|g: int| 0 <= g < e.lasts.len() ==> link_read(#[trigger] e.lasts[g]),
    ensures
        links_told(w, links, s, own, may_join(l, m.last, None, e.first, e.vars, w, x)),
        lefts_told(
            w,
            joint(e.vars, own, e.vars.len() as int),
            e.lasts,
            e.ones,
            zero,
            s,
            theirs,
            may_stand(l, m.last, None, e, w),
        ),
{
    lemma_links_told(l, m.last, None, e.first, e.vars, w, s, own, x, Value::Missing, links);
    lemma_lefts_told(l, m.last, None, e, w, s, own, theirs, zero, Value::Missing);
}

/// The inputs stand, and one of those that have to be there is events.
#[verifier::spinoff_prover]
proof fn lemma_asks_stand(
    m: Made,
    l: Lowering,
    window: Option<Window>,
    e: Lefts,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    zero: spec_fn(int, int) -> Value,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
)
    requires
        asks_alone(m, l, window, e, feds, zeros, zero, w, s, own, theirs, x, ctx, keep),
    ensures
        inputs_stand(l, m.last),
        exists|k: int| 0 <= k < e.first.len() && events_at(l, (#[trigger] e.first[k]).0 as int),
        all_told(l, m.last, window, e.first, e.vars, w, s, own, x),
        all_lefts_told(l, m.last, window, e, w, s, own, theirs),
        zeros_told(w, e, zero),
{
}

/// The joined rows of such a query with no window in `match` are the members of `joined`, one
/// for each, as often: `lacked::lemma_lacking_rows` with none of its premises about the keys and
/// tests of the joins.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_alone_rows(
    m: Made,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: Events,
    grouped: bool,
    said: Seq<Said>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    zero: spec_fn(int, int) -> Value,
    x: Said,
    p: means::Plan,
    at: Scope,
    s: Scope,
)
    requires
        is_up_apart(of, up, l, events, ctx.query, None, grouped),
        m.last == up.last,
        names_all(l, ctx.query),
        groups_read(ctx.query).len() == 0,
        says_plan(up.j, p),
        within(at, s),
        asks_alone(
            m,
            l,
            None,
            lefts_of(up.joins, up.apart, said),
            feds,
            zeros,
            zero,
            w,
            s,
            own_of_feds(feds),
            last_of_feds(feds, up.apart.links.len() as int),
            x,
            ctx,
            keep,
        ),
        feds.len() == up.apart.links.len() + up.apart.lasts.len(),
        forall|i: int|
            0 <= i < feds.len() ==> feeds(
                #[trigger] feds[i],
                (up.apart.links + up.apart.lasts)[i].plan,
            ) && fed_right(ctx, keep, (up.apart.links + up.apart.lasts)[i].var, feds[i])
                && feds[i].reads.world == w && feds[i].reads.at == s,
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_several(
                ctx,
                left_joint(
                    joint(vars_of(up.apart.links), own_of_feds(feds), up.apart.links.len() as int),
                    vars_of(up.apart.lasts),
                    up.apart.ones,
                    zero,
                    last_of_feds(feds, up.apart.links.len() as int),
                    up.apart.lasts.len() as int,
                ),
            ),
        ),
{
    let (links, lasts) = (up.apart.links, up.apart.lasts);
    let e = lefts_of(up.joins, up.apart, said);
    let n = links.len() as int;
    let own = own_of_feds(feds);
    let theirs = last_of_feds(feds, n);
    let hold = held_by(all_vars(e), feds);
    assert(inputs_stand(l, m.last) && exists|k: int|
        0 <= k < e.first.len() && events_at(l, (#[trigger] e.first[k]).0 as int)) by {
        lemma_asks_stand(m, l, None, e, feds, zeros, zero, w, s, own, theirs, x, ctx, keep);
    }
    lemma_up_read(of, up, l, events, ctx.query, None, grouped, said, p);
    let meets = may_join(l, m.last, None, e.first, e.vars, w, x);
    let with = may_stand(l, m.last, None, e, w);
    assert(all_vars(e) == vars_of(links) + vars_of(lasts));
    assert(vars_of(links).len() == n);
    lemma_parts_told(ctx, keep, w, links, lasts, s, feds);
    lemma_asks_told(m, l, e, links, feds, zeros, zero, w, s, own, theirs, x, ctx, keep);
    lemma_asks_apart(m, l, None, e, feds, zeros, zero, w, s, own, theirs, x, ctx, keep);
    lemma_several_rows(
        ctx,
        keep,
        w,
        links,
        lasts,
        up.apart.ones,
        zero,
        up.apart.first,
        up.j,
        p,
        at,
        s,
        own,
        theirs,
        hold,
        meets,
        with,
    );
}

// ---- With a window of blocks or hops
/// The first of the inputs that is events.
proof fn lemma_starts_first(l: Lowering, first: super::linked::Chained, k: int) -> (o: int)
    requires
        0 <= k < first.len(),
        events_at(l, first[k].0 as int),
    ensures
        starts_first(l, first, o),
    decreases k,
{
    if exists|m: int| 0 <= m < k && events_at(l, (#[trigger] first[m]).0 as int) {
        let m = choose|m: int| 0 <= m < k && events_at(l, (#[trigger] first[m]).0 as int);
        lemma_starts_first(l, first, m)
    } else {
        k
    }
}

/// The rows of the inputs that may be absent, in some window.
pub(super) open spec fn last_panes(feds: Seq<Fed>, panes: Seq<Option<Lie>>, n: int) -> spec_fn(
    int,
    Tuple,
    Bound,
) -> bool {
    |g: int, u: Tuple, b: Bound| all_panes(feds, panes)(n + g, u, b)
}

/// The same in the window that starts at a time.
pub(super) open spec fn last_pane(
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    n: int,
    start: int,
) -> spec_fn(int, Tuple, Bound) -> bool {
    |g: int, u: Tuple, b: Bound| one_pane(feds, panes, start)(n + g, u, b)
}

/// What is told of the left joins in every window is told of them in one, whose start is that of
/// each row of events there.
#[verifier::spinoff_prover]
proof fn lemma_lefts_one(
    l: Lowering,
    events: Events,
    window: Window,
    e: Lefts,
    w: World,
    s: Scope,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    start: int,
    k: int,
    every: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
)
    requires
        paned_right(l, all_inputs(e), window, w, s, ctx, asked, lie, every, feds, panes),
        every.len() == e.first.len() + e.lasts.len(),
        e.given.len() == e.lasts.len(),
        are_lefts(l, events, Some(window), e),
        starts_first(l, e.first, k),
        all_lefts_told(
            l,
            events,
            Some(window),
            e,
            w,
            s,
            all_panes(feds.take(e.first.len() as int), panes.take(e.first.len() as int)),
            last_panes(feds, panes, e.first.len() as int),
        ),
    ensures
        all_lefts_told(
            l,
            events,
            Some(window),
            e,
            w,
            s,
            one_pane(feds.take(e.first.len() as int), panes.take(e.first.len() as int), start),
            last_pane(feds, panes, e.first.len() as int, start),
        ),
        forall|g: int|
            0 <= g < e.lasts.len() ==> starts_told(
                l,
                Some(window),
                #[trigger] chain_of(e, g),
                rows_with(
                    e.first.len() as int,
                    one_pane(
                        feds.take(e.first.len() as int),
                        panes.take(e.first.len() as int),
                        start,
                    ),
                    last_pane(feds, panes, e.first.len() as int, start),
                    g,
                ),
                Value::Time(start),
            ),
        all_started(
            l,
            e,
            k,
            all_panes(feds.take(e.first.len() as int), panes.take(e.first.len() as int)),
            last_panes(feds, panes, e.first.len() as int),
        ),
{
    hide(all_told);
    let n = e.first.len() as int;
    let (f1, p1) = (feds.take(n), panes.take(n));
    let (any, own) = (all_panes(f1, p1), one_pane(f1, p1, start));
    let (any_last, theirs) = (last_panes(feds, panes, n), last_pane(feds, panes, n, start));
    let all = all_inputs(e);
    assert forall|i: int| 0 <= i < n implies #[trigger] all[i] == e.first[i] by {}
    assert forall|g: int| 0 <= g < e.lasts.len() implies #[trigger] all[n + g] == e.given[g] by {}
    assert forall|g: int| 0 <= g < e.lasts.len() implies l.optional@.contains(
        (#[trigger] e.given[g]).0,
    ) && all_told(
        l,
        events,
        Some(window),
        chain_of(e, g),
        vars_with(e, g),
        w,
        s,
        rows_with(n, own, theirs, g),
        e.said[g],
    ) by {
        let (more, less) = (rows_with(n, any, any_last, g), rows_with(n, own, theirs, g));
        assert forall|i: int, u: Tuple, b: Bound| #[trigger] less(i, u, b) implies more(
            i,
            u,
            b,
        ) by {
            if i < n {
                assert(paned_row(f1[i], p1[i], start, u, b));
            } else {
                assert(paned_row(feds[n + g], panes[n + g], start, u, b));
            }
        }
        lemma_told_less(
            l,
            events,
            Some(window),
            chain_of(e, g),
            vars_with(e, g),
            w,
            s,
            more,
            less,
            e.said[g],
        );
    }
    assert forall|g: int| 0 <= g < e.lasts.len() implies starts_told(
        l,
        Some(window),
        #[trigger] chain_of(e, g),
        rows_with(n, own, theirs, g),
        Value::Time(start),
    ) by {
        let (chain, less) = (chain_of(e, g), rows_with(n, own, theirs, g));
        assert forall|i: int, u: Tuple, b: Bound|
            0 <= i < chain.len() && events_at(l, chain[i].0 as int) && #[trigger] less(
                i,
                u,
                b,
            ) implies value_at(u.row, above(input_at(l, chain, i), "$ws"@)) == Value::Time(
            start,
        ) by {
            if i < n {
                assert(chain[i] == e.first[i]);
                assert(all[i] == e.first[i]);
                assert(f1[i] == feds[i] && p1[i] == panes[i]);
                assert(feds[i].reads.input == input_at(l, all, i));
                lemma_pane_start(feds[i], lie, start, u, b);
            } else {
                assert(chain[n] == e.given[g]);
                assert(all[n + g] == e.given[g]);
                assert(feds[n + g].reads.input == input_at(l, all, n + g));
                lemma_pane_start(feds[n + g], lie, start, u, b);
            }
        }
    }
    assert forall|u: Tuple, b: Bound| #[trigger] any(k, u, b) implies value_at(
        u.row,
        above(input_at(l, e.first, k), "$ws"@),
    ) is Time by {
        assert(all[k] == e.first[k]);
        assert(f1[k] == feds[k] && p1[k] == panes[k]);
        assert(feds[k].reads.input == input_at(l, all, k));
        let from = choose|from: int| #[trigger] paned_row(feds[k], panes[k], from, u, b);
        lemma_pane_start(feds[k], lie, from, u, b);
    }
    assert forall|g: int, u: Tuple, b: Bound| #[trigger]
        any_last(g, u, b) && 0 <= g < e.lasts.len() && events_at(
            l,
            e.given[g].0 as int,
        ) implies value_at(u.row, above(e.ones[g], "$ws"@)) is Time by {
        let i = n + g;
        assert(all[i] == e.given[g]);
        assert(feds[i].reads.input == input_at(l, all, i));
        let from = choose|from: int| #[trigger] paned_row(feds[i], panes[i], from, u, b);
        lemma_pane_start(feds[i], lie, from, u, b);
    }
}

/// The rows of the joins of the events that have to be there, in every window and in one.
#[verifier::spinoff_prover]
proof fn lemma_first_gives(
    l: Lowering,
    events: Events,
    window: Window,
    e: Lefts,
    w: World,
    s: Scope,
    x: Said,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    sp: Span,
    k: int,
    first: opentide_semantics::json::Json,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    gives: spec_fn(Text) -> Seq<Bound>,
)
    requires
        e.vars == vars_of(links),
        links.len() == e.first.len(),
        0 < links.len(),
        paned_right(l, e.first, window, w, s, ctx, asked, lie, links, feds, panes),
        joined_as(l, events, Some(window), e.first, links),
        spine(first, links, links.len() as int),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
        starts_first(l, e.first, k),
        all_told(l, events, Some(window), e.first, e.vars, w, s, all_panes(feds, panes), x),
        forall|i: int|
            0 <= i < links.len() ==> gives_inside(
                w,
                (#[trigger] links[i]).plan,
                s,
                |u: Tuple, b: Bound| all_panes(feds, panes)(i, u, b),
                |u: Tuple| in_pane(feds[i], panes[i], sp.start, u),
                gives(links[i].var),
                |u: Tuple, b: Bound| one_pane(feds, panes, sp.start)(i, u, b),
            ),
    ensures
        gives_inside(
            w,
            first,
            s,
            joint(e.vars, all_panes(feds, panes), links.len() as int),
            |t: Tuple| starts_at(input_at(l, e.first, k), sp.start, t),
            chosen(
                e.vars,
                gives,
                may_join(l, events, Some(window), e.first, e.vars, w, x),
                links.len() as int,
            ),
            joint(e.vars, one_pane(feds, panes, sp.start), links.len() as int),
        ),
{
    hide(all_told);
    hide(joined_as);
    hide(reached);
    hide(paned_right);
    hide(spine);
    let (all, own) = (all_panes(feds, panes), one_pane(feds, panes, sp.start));
    let (n, vars, some) = (links.len() as int, e.vars, Some(window));
    let meets = may_join(l, events, some, e.first, vars, w, x);
    let inside = |i: int, u: Tuple| in_pane(feds[i], panes[i], sp.start, u);
    let whole = all_start(feds, panes, sp.start);
    let begins = |t: Tuple| starts_at(input_at(l, e.first, k), sp.start, t);
    lemma_told_shape(l, events, window, e.first, w, s, x, links, all);
    lemma_one_told(
        l,
        events,
        window,
        e.first,
        w,
        s,
        x,
        ctx,
        asked,
        lie,
        sp.start,
        links,
        feds,
        panes,
    );
    lemma_links_told(l, events, some, e.first, vars, w, s, own, x, Value::Time(sp.start), links);
    lemma_links_inside(l, events, window, e.first, w, s, x, links, all, own);
    assert(feds.len() == links.len() && panes[k] is Some && forall|i: int|
        0 <= i < links.len() ==> (#[trigger] feds[i]).reads.input == input_at(l, e.first, i)) by {
        reveal(paned_right);
        assert(feds[k].reads.input == input_at(l, e.first, k));
    }
    lemma_all_inside(l, e.first, links, feds, panes, sp.start, all);
    assert(inputs_inside(w, links, s, gives, all, own, inside)) by {
        assert forall|i: int, p: means::Plan, at: Scope|
            #![trigger links[i], table(w, p, at)]
            0 <= i < links.len() && says_plan(links[i].plan, p) && within(at, s) implies (table(
            w,
            p,
            at,
        ) matches Ok(rows) ==> each_is(rows, |u: Tuple| exists|b: Bound| #[trigger] all(i, u, b))
            && matched(
            rows.filter(|u: Tuple| inside(i, u)),
            gives(links[i].var),
            |u: Tuple, b: Bound| own(i, u, b),
        )) by {
            let any = |u: Tuple, b: Bound| all_panes(feds, panes)(i, u, b);
            assert(gives_inside(
                w,
                links[i].plan,
                s,
                any,
                |u: Tuple| in_pane(feds[i], panes[i], sp.start, u),
                gives(links[i].var),
                |u: Tuple, b: Bound| one_pane(feds, panes, sp.start)(i, u, b),
            ));
            assert((|u: Tuple| inside(i, u)) =~= (|u: Tuple|
                in_pane(feds[i], panes[i], sp.start, u)));
            if let Ok(rows) = table(w, p, at) {
                let (f, g) = (
                    |u: Tuple| exists|b: Bound| #[trigger] any(u, b),
                    |u: Tuple| exists|b: Bound| #[trigger] all(i, u, b),
                );
                assert forall|m: int| 0 <= m < rows.len() implies g(#[trigger] rows[m]) by {
                    assert(f(rows[m]));
                    let b = choose|b: Bound| #[trigger] any(rows[m], b);
                    assert(all(i, rows[m], b));
                }
            }
        }
    }
    let any_first = joint(vars, all, n);
    assert forall|p: means::Plan, at: Scope| #[trigger]
        says_plan(first, p) && #[trigger] within(at, s) implies (table(w, p, at) matches Ok(rows)
        ==> each_is(rows, |t: Tuple| exists|q: Picks| #[trigger] any_first(t, q)) && matched(
        rows.filter(begins),
        chosen(vars, gives, meets, n),
        joint(vars, own, n),
    )) by {
        lemma_spine_inside(w, links, n, first, p, at, s, gives, all, own, inside, whole, meets);
        if let Ok(rows) = table(w, p, at) {
            let reach = |t: Tuple| reached(w, links, s, all, n, t);
            let known = |t: Tuple| exists|q: Picks| #[trigger] any_first(t, q);
            assert forall|i: int| 0 <= i < rows.len() implies known(#[trigger] rows[i]) && whole(
                n,
                rows[i],
            ) == begins(rows[i]) by {
                assert(reach(rows[i]));
                let q = lemma_reached_joint(w, links, s, all, n, rows[i]);
                assert(any_first(rows[i], q));
                lemma_start_whole(
                    l,
                    events,
                    window,
                    e.first,
                    w,
                    s,
                    x,
                    ctx,
                    asked,
                    lie,
                    sp.start,
                    links,
                    feds,
                    panes,
                    rows[i],
                    k,
                );
            }
            lemma_filter_same(rows, |t: Tuple| whole(n, t), begins);
        }
    }
}

/// Whether an input gives the rows of its variable's events in every window, and those of one in it.
spec fn is_inside(
    w: World,
    link: Link,
    s: Scope,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    i: int,
    start: int,
    gives: spec_fn(Text) -> Seq<Bound>,
) -> bool {
    gives_inside(
        w,
        link.plan,
        s,
        |u: Tuple, b: Bound| all_panes(feds, panes)(i, u, b),
        |u: Tuple| in_pane(feds[i], panes[i], start, u),
        gives(link.var),
        |u: Tuple, b: Bound| one_pane(feds, panes, start)(i, u, b),
    )
}

/// What is asked of the window.
#[verifier::spinoff_prover]
proof fn lemma_paned_window(
    l: Lowering,
    chain: super::linked::Chained,
    window: Window,
    w: World,
    s: Scope,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
    ensures
        feds.len() == links.len(),
        panes.len() == links.len(),
        super::joins::in_blocks(window),
        super::joins::pivot_of(window.kind) is None,
        forall|i: int|
            0 <= i < links.len() ==> (#[trigger] feds[i]).reads.input == input_at(l, chain, i),
        forall|i: int|
            0 <= i < links.len() ==> (#[trigger] panes[i] is Some <==> events_at(
                l,
                chain[i].0 as int,
            )),
{
    assert forall|i: int| 0 <= i < links.len() implies (#[trigger] panes[i] is Some <==> events_at(
        l,
        chain[i].0 as int,
    )) by {
        assert(feds[i].reads.world == w);
    }
}

/// Each input gives the rows of its variable's events.
#[verifier::spinoff_prover]
proof fn lemma_every_inside(
    l: Lowering,
    chain: super::linked::Chained,
    window: Window,
    w: World,
    s: Scope,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    sp: Span,
    every: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, every, feds, panes),
        vars_of(every).no_duplicates(),
        vars_of(every).to_set() == variables(ctx.query).to_set(),
        spans_of(ctx, asked).contains(sp),
    ensures
        forall|i: int|
            0 <= i < every.len() ==> is_inside(
                w,
                #[trigger] every[i],
                s,
                feds,
                panes,
                i,
                sp.start,
                sifted_of(options_of(ctx, keeps(ctx, Some(sp))), held_by(vars_of(every), feds)),
            ),
{
    let gives = sifted_of(options_of(ctx, keeps(ctx, Some(sp))), held_by(vars_of(every), feds));
    assert forall|i: int| 0 <= i < every.len() implies is_inside(
        w,
        #[trigger] every[i],
        s,
        feds,
        panes,
        i,
        sp.start,
        gives,
    ) by {
        assert(feds[i].reads.world == w);
        lemma_last_gives(ctx, asked, sp, every, feds, panes, window.seconds as int, lie, w, s, i);
    }
}

/// The same of the first inputs alone.
#[verifier::spinoff_prover]
proof fn lemma_taken_paned(
    l: Lowering,
    e: Lefts,
    window: Window,
    w: World,
    s: Scope,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    lasts: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
)
    requires
        paned_right(l, all_inputs(e), window, w, s, ctx, asked, lie, links + lasts, feds, panes),
        links.len() == e.first.len(),
    ensures
        paned_right(
            l,
            e.first,
            window,
            w,
            s,
            ctx,
            asked,
            lie,
            links,
            feds.take(links.len() as int),
            panes.take(links.len() as int),
        ),
{
    let n = links.len() as int;
    let (f1, p1) = (feds.take(n), panes.take(n));
    let (every, all) = (links + lasts, all_inputs(e));
    assert forall|i: int| 0 <= i < links.len() implies {
        &&& feeds_paned(#[trigger] f1[i], p1[i], window.seconds as int, links[i].plan)
        &&& fed_right(ctx, any_row(), links[i].var, f1[i])
        &&& clocked(ctx, links[i].var, f1[i], p1[i])
        &&& f1[i].reads.world == w
        &&& f1[i].reads.at == s
        &&& f1[i].reads.input == input_at(l, e.first, i)
        &&& p1[i] == if events_at(l, e.first[i].0 as int) {
            Some(lie)
        } else {
            None
        }
    } by {
        assert(every[i] == links[i]);
        assert(f1[i] == feds[i] && p1[i] == panes[i]);
        assert(all[i] == e.first[i]);
    }
}

/// The joins of the events that have to be there give what is chosen of their events.
#[verifier::spinoff_prover]
proof fn lemma_first_inside(
    l: Lowering,
    events: Events,
    window: Window,
    e: Lefts,
    w: World,
    s: Scope,
    x: Said,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    sp: Span,
    k: int,
    first: opentide_semantics::json::Json,
    links: Seq<Link>,
    lasts: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    gives: spec_fn(Text) -> Seq<Bound>,
)
    requires
        e.vars == vars_of(links),
        links.len() == e.first.len(),
        0 < links.len(),
        feds.len() == links.len() + lasts.len(),
        panes.len() == feds.len(),
        paned_right(
            l,
            e.first,
            window,
            w,
            s,
            ctx,
            asked,
            lie,
            links,
            feds.take(links.len() as int),
            panes.take(links.len() as int),
        ),
        joined_as(l, events, Some(window), e.first, links),
        spine(first, links, links.len() as int),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
        starts_first(l, e.first, k),
        all_told(
            l,
            events,
            Some(window),
            e.first,
            e.vars,
            w,
            s,
            all_panes(feds.take(links.len() as int), panes.take(links.len() as int)),
            x,
        ),
        forall|i: int|
            0 <= i < (links + lasts).len() ==> is_inside(
                w,
                #[trigger] (links + lasts)[i],
                s,
                feds,
                panes,
                i,
                sp.start,
                gives,
            ),
    ensures
        gives_inside(
            w,
            first,
            s,
            joint(
                e.vars,
                all_panes(feds.take(links.len() as int), panes.take(links.len() as int)),
                links.len() as int,
            ),
            |t: Tuple| starts_at(input_at(l, e.first, k), sp.start, t),
            chosen(
                e.vars,
                gives,
                may_join(l, events, Some(window), e.first, e.vars, w, x),
                links.len() as int,
            ),
            joint(
                e.vars,
                one_pane(feds.take(links.len() as int), panes.take(links.len() as int), sp.start),
                links.len() as int,
            ),
        ),
{
    let n = links.len() as int;
    let (f1, p1) = (feds.take(n), panes.take(n));
    let every = links + lasts;
    assert forall|i: int| 0 <= i < links.len() implies gives_inside(
        w,
        (#[trigger] links[i]).plan,
        s,
        |u: Tuple, b: Bound| all_panes(f1, p1)(i, u, b),
        |u: Tuple| in_pane(f1[i], p1[i], sp.start, u),
        gives(links[i].var),
        |u: Tuple, b: Bound| one_pane(f1, p1, sp.start)(i, u, b),
    ) by {
        assert(every[i] == links[i]);
        assert(f1[i] == feds[i] && p1[i] == panes[i]);
        assert((|u: Tuple, b: Bound| all_panes(f1, p1)(i, u, b)) =~= (|u: Tuple, b: Bound|
            all_panes(feds, panes)(i, u, b)));
        assert((|u: Tuple, b: Bound| one_pane(f1, p1, sp.start)(i, u, b)) =~= (|u: Tuple, b: Bound|
            one_pane(feds, panes, sp.start)(i, u, b)));
    }
    lemma_first_gives(
        l,
        events,
        window,
        e,
        w,
        s,
        x,
        ctx,
        asked,
        lie,
        sp,
        k,
        first,
        links,
        f1,
        p1,
        gives,
    );
}

/// The inputs that may be absent give the rows of their events.
#[verifier::spinoff_prover]
proof fn lemma_last_inside(
    l: Lowering,
    e: Lefts,
    w: World,
    s: Scope,
    start: int,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    gives: spec_fn(Text) -> Seq<Bound>,
    events: Events,
    window: Window,
)
    requires
        links.len() == e.first.len(),
        feds.len() == links.len() + e.lasts.len(),
        panes.len() == feds.len(),
        are_lefts(l, events, Some(window), e),
        forall|i: int|
            0 <= i < feds.len() ==> (#[trigger] feds[i]).reads.input == input_at(
                l,
                all_inputs(e),
                i,
            ),
        forall|i: int|
            0 <= i < feds.len() ==> (#[trigger] panes[i] is Some <==> events_at(
                l,
                all_inputs(e)[i].0 as int,
            )),
        forall|i: int|
            0 <= i < (links + e.lasts).len() ==> is_inside(
                w,
                #[trigger] (links + e.lasts)[i],
                s,
                feds,
                panes,
                i,
                start,
                gives,
            ),
    ensures
        forall|g: int|
            0 <= g < e.lasts.len() ==> gives_inside(
                w,
                (#[trigger] e.lasts[g]).plan,
                s,
                |u: Tuple, b: Bound| last_panes(feds, panes, links.len() as int)(g, u, b),
                |u: Tuple| is_within(l, e, start)(g, u),
                gives(e.lasts[g].var),
                |u: Tuple, b: Bound| last_pane(feds, panes, links.len() as int, start)(g, u, b),
            ),
{
    let (n, every, all) = (links.len() as int, links + e.lasts, all_inputs(e));
    let (any_last, theirs) = (last_panes(feds, panes, n), last_pane(feds, panes, n, start));
    assert forall|g: int| 0 <= g < e.lasts.len() implies gives_inside(
        w,
        (#[trigger] e.lasts[g]).plan,
        s,
        |u: Tuple, b: Bound| any_last(g, u, b),
        |u: Tuple| is_within(l, e, start)(g, u),
        gives(e.lasts[g].var),
        |u: Tuple, b: Bound| theirs(g, u, b),
    ) by {
        let i = n + g;
        assert(every[i] == e.lasts[g]);
        assert(all[i] == e.given[g]);
        assert(feds[i].reads.input == input_at(l, all, i));
        assert(e.ones[g] == feds[i].reads.input) by {
            assert(e.given[g] == all[i]);
        }
        assert(panes[i] is Some <==> events_at(l, all[i].0 as int));
        assert((|u: Tuple, b: Bound| any_last(g, u, b)) =~= (|u: Tuple, b: Bound|
            all_panes(feds, panes)(i, u, b)));
        assert((|u: Tuple, b: Bound| theirs(g, u, b)) =~= (|u: Tuple, b: Bound|
            one_pane(feds, panes, start)(i, u, b)));
        assert((|u: Tuple| is_within(l, e, start)(g, u)) =~= (|u: Tuple|
            in_pane(feds[i], panes[i], start, u)));
    }
}

/// Each row of the joins has the start of a window of the meaning.
#[verifier::spinoff_prover]
proof fn lemma_each_started(
    m: Made,
    l: Lowering,
    window: Window,
    e: Lefts,
    w: World,
    s: Scope,
    x: Said,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    k: int,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    any_last: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int, int) -> Value,
    t: Tuple,
)
    requires
        are_lefts(l, m.last, Some(window), e),
        all_lefts_told(l, m.last, Some(window), e, w, s, all_panes(feds, panes), any_last),
        all_told(l, m.last, Some(window), e.first, e.vars, w, s, all_panes(feds, panes), x),
        e.vars == vars_of(links),
        links.len() == e.first.len(),
        joined_as(l, m.last, Some(window), e.first, links),
        paned_right(l, e.first, window, w, s, ctx, asked, lie, links, feds, panes),
        starts_first(l, e.first, k),
        variables(ctx.query).contains(links[k].var),
        exists|q: Picks| #[trigger]
            left_joint(
                joint(e.vars, all_panes(feds, panes), links.len() as int),
                vars_of(e.lasts),
                e.ones,
                zero,
                any_last,
                e.lasts.len() as int,
            )(t, q),
    ensures
        starts_some(ctx, asked, value_at(t.row, above(input_at(l, e.first, k), "$ws"@))),
{
    let g = e.lasts.len() as int;
    let first = joint(e.vars, all_panes(feds, panes), links.len() as int);
    let q = choose|q: Picks| #[trigger]
        left_joint(first, vars_of(e.lasts), e.ones, zero, any_last, g)(t, q);
    let (low, o) = lemma_start_first(
        l,
        m.last,
        Some(window),
        e,
        w,
        s,
        all_panes(feds, panes),
        any_last,
        zero,
        first,
        k,
        g,
        t,
        q,
    );
    lemma_told_shape(l, m.last, window, e.first, w, s, x, links, all_panes(feds, panes));
    lemma_paned_window(l, e.first, window, w, s, ctx, asked, lie, links, feds, panes);
    assert(panes[k] is Some);
    lemma_start_picked(l, e.first, window, w, s, ctx, asked, lie, links, feds, panes, low, o, k);
}

/// The joined rows of such a query with a tumbling or hopping window in `match` that start with
/// one window are the members of `joined` for it, one for each, as often: each event that may be
/// absent stands beside those of its own window alone. The start is that of the event at `k`, the
/// first of those that have to be there. No row has a start there that is no window's
/// (`starts_some`), so the rows of the windows of the meaning are all there are.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_alone_inside(
    m: Made,
    ctx: Ctx,
    w: World,
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: Events,
    window: Window,
    grouped: bool,
    said: Seq<Said>,
    asked: Matched,
    lie: Lie,
    sp: Span,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    zeros: spec_fn(int, int) -> Text,
    zero: spec_fn(int, int) -> Value,
    x: Said,
    p: means::Plan,
    at: Scope,
    s: Scope,
) -> (k: int)
    requires
        is_up_apart(of, up, l, events, ctx.query, Some(window), grouped),
        m.last == up.last,
        names_all(l, ctx.query),
        groups_read(ctx.query).len() == 0,
        says_plan(up.j, p),
        within(at, s),
        spans_of(ctx, asked).contains(sp),
        paned_right(
            l,
            all_inputs(lefts_of(up.joins, up.apart, said)),
            window,
            w,
            s,
            ctx,
            asked,
            lie,
            up.apart.links + up.apart.lasts,
            feds,
            panes,
        ),
        asks_alone(
            m,
            l,
            Some(window),
            lefts_of(up.joins, up.apart, said),
            feds,
            zeros,
            zero,
            w,
            s,
            all_panes(
                feds.take(up.apart.links.len() as int),
                panes.take(up.apart.links.len() as int),
            ),
            last_panes(feds, panes, up.apart.links.len() as int),
            x,
            ctx,
            keeps(ctx, Some(sp)),
        ),
    ensures
        starts_first(l, up.joins[0]@[0]@, k),
        table(w, p, at) matches Ok(rows) ==> matched(
            rows.filter(|t: Tuple| starts_at(input_at(l, up.joins[0]@[0]@, k), sp.start, t)),
            joined(ctx, keeps(ctx, Some(sp))),
            row_of_several(
                ctx,
                left_joint(
                    joint(
                        vars_of(up.apart.links),
                        one_pane(
                            feds.take(up.apart.links.len() as int),
                            panes.take(up.apart.links.len() as int),
                            sp.start,
                        ),
                        up.apart.links.len() as int,
                    ),
                    vars_of(up.apart.lasts),
                    up.apart.ones,
                    zero,
                    last_pane(feds, panes, up.apart.links.len() as int, sp.start),
                    up.apart.lasts.len() as int,
                ),
            ),
        ) && forall|i: int|
            0 <= i < rows.len() ==> starts_some(
                ctx,
                asked,
                value_at((#[trigger] rows[i]).row, above(input_at(l, up.joins[0]@[0]@, k), "$ws"@)),
            ),
{
    let (links, lasts) = (up.apart.links, up.apart.lasts);
    let e = lefts_of(up.joins, up.apart, said);
    let n = links.len() as int;
    let keep = keeps(ctx, Some(sp));
    let some = Some(window);
    let hold = held_by(all_vars(e), feds);
    let (f1, p1) = (feds.take(n), panes.take(n));
    let (any, own) = (all_panes(f1, p1), one_pane(f1, p1, sp.start));
    let (any_last, theirs) = (last_panes(feds, panes, n), last_pane(feds, panes, n, sp.start));
    let (every, all) = (links + lasts, all_inputs(e));
    lemma_asks_stand(m, l, some, e, feds, zeros, zero, w, s, any, any_last, x, ctx, keep);
    lemma_paned_window(l, all, window, w, s, ctx, asked, lie, every, feds, panes);
    lemma_up_read(of, up, l, events, ctx.query, some, grouped, said, p);
    let o = choose|o: int| 0 <= o < n && events_at(l, (#[trigger] e.first[o]).0 as int);
    let k = lemma_starts_first(l, e.first, o);
    let meets = may_join(l, m.last, some, e.first, e.vars, w, x);
    let with = may_stand(l, m.last, some, e, w);
    let gives = sifted_of(options_of(ctx, keep), hold);
    assert(vars_of(links).len() == n);
    assert(e.given.len() == lasts.len());
    lemma_every_inside(l, all, window, w, s, ctx, asked, lie, sp, every, feds, panes);
    // the joins of those that have to be there
    lemma_taken_paned(l, e, window, w, s, ctx, asked, lie, links, lasts, feds, panes);
    lemma_first_inside(
        l,
        m.last,
        window,
        e,
        w,
        s,
        x,
        ctx,
        asked,
        lie,
        sp,
        k,
        up.apart.first,
        links,
        lasts,
        feds,
        panes,
        gives,
    );
    // the left joins
    lemma_lefts_one(l, m.last, window, e, w, s, ctx, asked, lie, sp.start, k, every, feds, panes);
    lemma_last_inside(l, e, w, s, sp.start, links, feds, panes, gives, m.last, window);
    lemma_lefts_inside(
        l,
        m.last,
        window,
        e,
        w,
        s,
        any,
        any_last,
        own,
        theirs,
        zero,
        gives,
        k,
        sp.start,
    );
    lemma_asks_apart(m, l, some, e, feds, zeros, zero, w, s, any, any_last, x, ctx, keep);
    lemma_several_inside(
        ctx,
        keep,
        w,
        vars_of(links),
        lasts,
        up.apart.ones,
        zero,
        up.apart.first,
        up.j,
        p,
        at,
        s,
        joint(e.vars, any, n),
        joint(e.vars, own, n),
        any_last,
        theirs,
        |t: Tuple| starts_at(input_at(l, e.first, k), sp.start, t),
        is_within(l, e, sp.start),
        hold,
        meets,
        with,
    );
    assert(variables(ctx.query).contains(links[k].var)) by {
        assert(vars_of(links)[k] == links[k].var);
        assert(vars_of(links).to_set().contains(links[k].var));
        assert(variables(ctx.query).to_set().contains(links[k].var));
    }
    if let Ok(rows) = table(w, p, at) {
        let g = lasts.len() as int;
        let first = joint(e.vars, any, n);
        assert forall|i: int| 0 <= i < rows.len() implies starts_some(
            ctx,
            asked,
            value_at((#[trigger] rows[i]).row, above(input_at(l, e.first, k), "$ws"@)),
        ) by {
            assert(exists|q: Picks| #[trigger]
                left_joint(first, vars_of(lasts), up.apart.ones, zero, any_last, g)(rows[i], q));
            lemma_each_started(
                m,
                l,
                window,
                e,
                w,
                s,
                x,
                ctx,
                asked,
                lie,
                k,
                links,
                f1,
                p1,
                any_last,
                zero,
                rows[i],
            );
        }
    }
    k
}

} // verus!
