//! What `assemble` gives of a query of which some events may be absent is what the theorems of
//! `yaral::absent_all` ask of its joins.
//!
//! What is proved: where the joins are plain but for the events that may be absent
//! (`apart::joins_apart`), the rows below the `group` or the columns are a left join for each of
//! those events, in an order of the lowering's, with the event's zeros above it, over the joins of
//! the events that have to be there; each event is joined once, and by a left join just where the
//! meaning says that it may be absent ([`lemma_apart_vars`]). So these rows are the members of
//! `stages::events::joined` ([`lemma_lacking_rows`]), and with a window those of it
//! ([`lemma_lacking_inside`]).
//!
//! What it asks: that the lowering has an input for each variable of the query, and takes for one
//! that may be absent what the meaning does ([`names_all`]); and, of the keys and tests that the
//! joins have (`joins::link_to`: a key for each placeholder that an input shares with those before
//! it, and for the window's start), that they hold where the meaning's lines do
//! (`absent_all::lefts_told`, `absent_all::lefts_inside`, `absent_all::told_apart`), which
//! `yaral::lefts` and `yaral::together` prove; `yaral::alone` puts them together.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::algebra::seqs::lemma_filter_has;
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::Query;
use vstd::prelude::*;

use super::Lowering;
use super::absent::Chain;
use super::absent_all::{
    gives_inside, left_joint, left_spine, lefts_inside, lefts_told, lemma_several_inside,
    lemma_several_rows, row_of_several, told_apart,
};
use super::apart::{UpApart, are_chains, is_up_apart, parted};
use super::chosen::chosen;
use super::joins::{Apart, is_order, joined_apart_as};
use super::matched::matched;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx, Picks, joined};
use super::meaning::stages::reads::variables;
use super::members::{options_of, sifted_of};
use super::paired::{inputs_told, joint, links_told, spine, vars_of};
use super::query::{Events, Window};
use super::whole::Whole;
use crate::made::says_plan;
use crate::told::rows::within;

verus! {

/// The variable of an input.
pub(super) open spec fn var_at(l: Lowering, i: usize) -> Text {
    l.inputs@[i as int].var@
}

/// Whether a lowering has an input for each variable of a query, each of its own, and takes those
/// for absent that may be.
pub(super) open spec fn names_all(l: Lowering, query: Query) -> bool {
    &&& forall|i: usize, k: usize|
        i < l.inputs@.len() && k < l.inputs@.len() && i != k ==> #[trigger] var_at(l, i)
            != #[trigger] var_at(l, k)
    &&& forall|i: usize|
        i < l.inputs@.len() ==> variables(query).contains(#[trigger] var_at(l, i)) && (
        l.optional@.contains(i) <==> may_lack(query).contains(var_at(l, i)))
    &&& forall|x: Text| #[trigger]
        variables(query).contains(x) ==> exists|i: usize|
            i < l.inputs@.len() && #[trigger] var_at(l, i) == x
    &&& forall|x: Text| #[trigger] may_lack(query).contains(x) ==> variables(query).contains(x)
}

/// What is left of a sequence has nothing twice.
proof fn lemma_filter_once(of: Seq<usize>, f: spec_fn(usize) -> bool)
    requires
        of.no_duplicates(),
    ensures
        of.filter(f).no_duplicates(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let (rest, last) = (of.drop_last(), of.last());
        assert(rest.no_duplicates());
        lemma_filter_once(rest, f);
        lemma_filter_has(rest, f, last);
        assert(!rest.contains(last));
    }
}

/// The inputs that may be absent, or the others, each once.
pub(super) proof fn lemma_parted(l: Lowering, order: Seq<usize>, absent: bool)
    requires
        is_order(order, l.inputs@.len() as int),
    ensures
        parted(l, order, absent).no_duplicates(),
        forall|i: usize| #[trigger]
            parted(l, order, absent).contains(i) <==> i < l.inputs@.len() && l.optional@.contains(i)
                == absent,
{
    let f = |i: usize| l.optional@.contains(i) == absent;
    lemma_filter_once(order, f);
    assert forall|i: usize| #[trigger]
        parted(l, order, absent).contains(i) <==> i < l.inputs@.len() && l.optional@.contains(i)
            == absent by {
        lemma_filter_has(order, f, i);
        if order.contains(i) {
            let k = order.index_of(i);
            assert(order[k] == i);
        }
    }
}

/// The variables of some inputs, each once.
proof fn lemma_vars(l: Lowering, query: Query, of: Seq<usize>, vars: Seq<Text>)
    requires
        names_all(l, query),
        of.no_duplicates(),
        forall|i: usize| #[trigger] of.contains(i) ==> i < l.inputs@.len(),
        vars.len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> #[trigger] vars[k] == var_at(l, of[k]),
    ensures
        vars.no_duplicates(),
        forall|x: Text| #[trigger]
            vars.to_set().contains(x) <==> exists|i: usize|
                of.contains(i) && #[trigger] var_at(l, i) == x,
{
    assert forall|a: int, b: int| 0 <= a < b < vars.len() implies vars[a] != vars[b] by {
        assert(of.contains(of[a]) && of.contains(of[b]));
        assert(of[a] != of[b]);
    }
    assert forall|x: Text| #[trigger] vars.to_set().contains(x) implies exists|i: usize|
        of.contains(i) && #[trigger] var_at(l, i) == x by {
        let k = choose|k: int| 0 <= k < vars.len() && vars[k] == x;
        assert(of.contains(of[k]) && var_at(l, of[k]) == x);
    }
    assert forall|x: Text|
        (exists|i: usize|
            of.contains(i) && #[trigger] var_at(l, i)
                == x) implies #[trigger] vars.to_set().contains(x) by {
        let i = choose|i: usize| of.contains(i) && #[trigger] var_at(l, i) == x;
        let k = of.index_of(i);
        assert(vars[k] == x);
    }
}

/// The joins are of the variables of the query, each once, and the left joins are those of the
/// variables that may have no event.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_apart_vars(
    l: Lowering,
    last: Events,
    query: Query,
    window: Option<Window>,
    order: Seq<usize>,
    joins: Seq<Vec<Chain>>,
    j: formal::Json,
    apart: Apart,
)
    requires
        names_all(l, query),
        is_order(order, l.inputs@.len() as int),
        are_chains(joins, parted(l, order, false), parted(l, order, true)),
        joined_apart_as(l, last, window, joins, j, apart),
        joins[0]@[0]@.len() > 0,
    ensures
        apart.links.len() > 0,
        vars_of(apart.links).no_duplicates(),
        vars_of(apart.lasts).no_duplicates(),
        vars_of(apart.links).to_set().disjoint(vars_of(apart.lasts).to_set()),
        variables(query).to_set() == vars_of(apart.links).to_set().union(
            vars_of(apart.lasts).to_set(),
        ),
        may_lack(query) == vars_of(apart.lasts).to_set(),
        spine(apart.first, apart.links, apart.links.len() as int),
        left_spine(j, apart.first, apart.lasts, apart.ones, apart.lasts.len() as int),
{
    hide(spine);
    hide(left_spine);
    hide(may_lack);
    hide(variables);
    hide(super::joins::keys_said);
    hide(super::joins::tests_said);
    hide(super::joins::plan_of);
    let (there, absent) = (parted(l, order, false), parted(l, order, true));
    let (some, others) = (vars_of(apart.links), vars_of(apart.lasts));
    lemma_parted(l, order, false);
    lemma_parted(l, order, true);
    assert forall|k: int| 0 <= k < there.len() implies #[trigger] some[k] == var_at(
        l,
        there[k],
    ) by {
        assert(joins[0]@[0]@[k].0 == there[k]);
        assert(super::joins::link_on(l, last, window, joins[0]@[0]@, k, apart.links[k]));
    }
    assert forall|g: int| 0 <= g < absent.len() implies #[trigger] others[g] == var_at(
        l,
        absent[g],
    ) by {
        assert(super::joins::is_last(l, last, window, joins, g, apart.lasts[g], apart.ones[g]));
        assert(joins[g + 1]@[0]@[0].0 == absent[g]);
    }
    lemma_vars(l, query, there, some);
    lemma_vars(l, query, absent, others);
    assert(some.to_set().disjoint(others.to_set())) by {
        assert forall|x: Text| some.to_set().contains(x) implies !others.to_set().contains(x) by {
            if others.to_set().contains(x) {
                let a = choose|i: usize| there.contains(i) && #[trigger] var_at(l, i) == x;
                let b = choose|i: usize| absent.contains(i) && #[trigger] var_at(l, i) == x;
                assert(a != b);
            }
        }
    }
    assert(variables(query).to_set() =~= some.to_set().union(others.to_set())) by {
        assert forall|x: Text| #[trigger]
            variables(query).contains(x) implies some.to_set().contains(x)
            || others.to_set().contains(x) by {
            let i = choose|i: usize| i < l.inputs@.len() && #[trigger] var_at(l, i) == x;
            assert(there.contains(i) || absent.contains(i));
        }
    }
    assert(may_lack(query) =~= others.to_set()) by {
        assert forall|x: Text| may_lack(query).contains(x) implies others.to_set().contains(x) by {
            assert(variables(query).contains(x));
            let i = choose|i: usize| i < l.inputs@.len() && #[trigger] var_at(l, i) == x;
            assert(absent.contains(i));
        }
    }
}

/// The joined rows of such a query, with no window in `match`, are the members of `joined`, one
/// for each, as often: [`lemma_several_rows`] of the joins that the lowering made.
pub(super) proof fn lemma_lacking_rows(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: Events,
    window: Option<Window>,
    grouped: bool,
    zero: spec_fn(int, int) -> Value,
    p: means::Plan,
    at: Scope,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with: spec_fn(int, Picks) -> bool,
)
    requires
        is_up_apart(of, up, l, events, ctx.query, window, grouped),
        names_all(l, ctx.query),
        groups_read(ctx.query).len() == 0,
        says_plan(up.j, p),
        within(at, s),
        inputs_told(w, up.apart.links, s, sifted_of(options_of(ctx, keep), hold), own),
        links_told(w, up.apart.links, s, own, meets),
        forall|q: Picks| #[trigger] meets(0, q),
        inputs_told(w, up.apart.lasts, s, sifted_of(options_of(ctx, keep), hold), theirs),
        lefts_told(
            w,
            joint(vars_of(up.apart.links), own, up.apart.links.len() as int),
            up.apart.lasts,
            up.apart.ones,
            zero,
            s,
            theirs,
            with,
        ),
        told_apart(ctx, keep, vars_of(up.apart.links), vars_of(up.apart.lasts), hold, meets, with),
    ensures
        !grouped ==> of.from == up.j,
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_several(
                ctx,
                left_joint(
                    joint(vars_of(up.apart.links), own, up.apart.links.len() as int),
                    vars_of(up.apart.lasts),
                    up.apart.ones,
                    zero,
                    theirs,
                    up.apart.lasts.len() as int,
                ),
            ),
        ),
{
    hide(lefts_told);
    hide(links_told);
    hide(inputs_told);
    hide(told_apart);
    hide(spine);
    hide(left_spine);
    hide(names_all);
    hide(may_lack);
    hide(matched);
    lemma_apart_vars(l, up.last, ctx.query, window, up.order, up.joins, up.j, up.apart);
    lemma_several_rows(
        ctx,
        keep,
        w,
        up.apart.links,
        up.apart.lasts,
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

/// The same with a window in `match`: [`lemma_several_inside`] of the joins that the lowering
/// made.
pub(super) proof fn lemma_lacking_inside(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: Events,
    window: Option<Window>,
    grouped: bool,
    zero: spec_fn(int, int) -> Value,
    p: means::Plan,
    at: Scope,
    s: Scope,
    any_first: spec_fn(Tuple, Picks) -> bool,
    is_first: spec_fn(Tuple, Picks) -> bool,
    any: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    start: spec_fn(Tuple) -> bool,
    inside: spec_fn(int, Tuple) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with: spec_fn(int, Picks) -> bool,
)
    requires
        is_up_apart(of, up, l, events, ctx.query, window, grouped),
        names_all(l, ctx.query),
        groups_read(ctx.query).len() == 0,
        says_plan(up.j, p),
        within(at, s),
        gives_inside(
            w,
            up.apart.first,
            s,
            any_first,
            start,
            chosen(
                vars_of(up.apart.links),
                sifted_of(options_of(ctx, keep), hold),
                meets,
                vars_of(up.apart.links).len() as int,
            ),
            is_first,
        ),
        lefts_inside(
            w,
            up.apart.lasts,
            up.apart.ones,
            zero,
            s,
            any_first,
            is_first,
            any,
            own,
            start,
            inside,
            sifted_of(options_of(ctx, keep), hold),
            with,
        ),
        told_apart(ctx, keep, vars_of(up.apart.links), vars_of(up.apart.lasts), hold, meets, with),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows.filter(start),
            joined(ctx, keep),
            row_of_several(
                ctx,
                left_joint(
                    is_first,
                    vars_of(up.apart.lasts),
                    up.apart.ones,
                    zero,
                    own,
                    up.apart.lasts.len() as int,
                ),
            ),
        ),
{
    hide(lefts_inside);
    hide(gives_inside);
    hide(told_apart);
    hide(spine);
    hide(left_spine);
    hide(names_all);
    hide(may_lack);
    hide(matched);
    lemma_apart_vars(l, up.last, ctx.query, window, up.order, up.joins, up.j, up.apart);
    lemma_several_inside(
        ctx,
        keep,
        w,
        vars_of(up.apart.links),
        up.apart.lasts,
        up.apart.ones,
        zero,
        up.apart.first,
        up.j,
        p,
        at,
        s,
        any_first,
        is_first,
        any,
        own,
        start,
        inside,
        hold,
        meets,
        with,
    );
}

} // verus!
