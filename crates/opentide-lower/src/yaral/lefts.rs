//! What the keys of the left joins say of the events that may be absent.
//!
//! What is proved, of the joins that `joins` writes for events that may be absent and are not
//! tested against each other (`joins::joined_apart_as`): a row on the left of such a join shows the
//! rows of the events that have to be there, whichever others stand with them, with their columns
//! and placeholders, since the columns of another event and its zeros have names of their own
//! ([`lemma_first_shown`]); and all that the join compares is of those, since each placeholder is
//! one of an event that has to be there, no equality is between two that may be absent, and the
//! window's start is read from the first that has one ([`lemma_link_moves`]). So each left join is
//! the join of its event with those that have to be there alone, of which `yaral::linked` says
//! what it lets through ([`lemma_lefts_told`]), and with a window in `match` it keeps an event to
//! the rows of its own window ([`lemma_lefts_inside`]).
//!
//! What it asks is [`first_stands`] of the query, and of each left join what `linked::all_told`
//! asks of the joins of the others and it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, holds, one, value_at};
use opentide_semantics::words::Clash;
use vstd::prelude::*;

use super::absent_all::{
    gives_inside, is_filled, left_inside, left_joint, left_spine, lefts_inside, lefts_told,
    stays_inside, zeros_worth,
};
use super::absent_rows::left_row;
use super::by_window::{all_panes, each_is, lemma_input_inside, one_pane};
use super::carried::{above, lemma_field_gives, lemma_not_above};
use super::columns::reads;
use super::fed::{Fed, fed_right, held_by};
use super::fields::Input;
use super::fits::read_term;
use super::joins::{
    by_placeholder, entity_with, events_at, in_blocks, inputs_of, is_column, is_turned, keys_said,
    link_on, link_to, may_time, none_alone, of_pair, of_window, shares, tests_said, ties,
};
use super::joint::{
    lemma_above_apart, lemma_joint_rows, lemma_not_there, named_apart, of_placeholder, rows_apart,
};
use super::linked::{
    Chained, Said, all_told, given_apart, input_at, inputs_at, is_first, lemma_carried_name,
    lemma_column_at, lemma_left, lemma_left_told, lemma_link_read, lemma_worth_is, link_read, mark,
    may_join, plain_inputs, shows, shows_left, stands_left, starts_told,
};
use super::matched::matched;
use super::meaning::stages::events::Ctx as MeansCtx;
use super::meaning::stages::events::{Bound, Picks};
use super::meaning::stages::groups::{Span, keeps, nanos, spans_of};
use super::meaning::stages::reads::variables;
use super::members::{options_of, sifted_of};
use super::paired::{
    Link, joined_row, joins, joint, key_values, link_tells, link_told, pass, vars_of,
};
use super::plans::{are_zeroed, zeros_set};
use super::query::{Events, Window};
use super::spans::{Lie, lies};
use super::steps::{is_step, lemma_set_read, set_members};
use super::windowed::{any_row, clocked, feeds_paned, in_pane};
use super::{Ctx, Lowering};
use crate::form::Term;
use crate::made::says_plan;
use crate::told::joined::lemma_pair_columns;
use crate::told::met::as_one;
use crate::told::rows::within;
use crate::words::JoinKind;
use opentide_semantics::meaning::table;
use opentide_yaral::reading::Window as Matched;

verus! {

/// The joins of a query of which some events may be absent.
pub(super) ghost struct Lefts {
    /// The inputs that have to be there, in the order of their joins, and their variables.
    pub first: Chained,
    pub vars: Seq<Text>,
    /// Those that may be absent, with the conditions that their joins were given.
    pub given: Chained,
    /// Their left joins, and their inputs.
    pub lasts: Seq<Link>,
    pub ones: Seq<Input>,
    /// What the lines read of the first inputs and of each of them.
    pub said: Seq<Said>,
}

/// The first inputs and one that may be absent.
pub(super) open spec fn chain_of(e: Lefts, g: int) -> Chained {
    e.first.push(e.given[g])
}

/// Their variables.
pub(super) open spec fn vars_with(e: Lefts, g: int) -> Seq<Text> {
    e.vars.push(e.lasts[g].var)
}

/// Their rows.
pub(super) open spec fn rows_with(
    n: int,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    g: int,
) -> spec_fn(int, Tuple, Bound) -> bool {
    |i: int, u: Tuple, b: Bound|
        if i < n {
            own(i, u, b)
        } else {
            theirs(g, u, b)
        }
}

/// The inputs before one that may be absent.
pub(super) open spec fn before_it(e: Lefts, g: int) -> Seq<usize> {
    inputs_of(e.first, e.first.len() as int) + inputs_of(e.given, g)
}

/// Whether each zero value of an input that may be absent is worth what it says.
pub(super) open spec fn zeros_told(w: World, e: Lefts, zero: spec_fn(int, int) -> Value) -> bool {
    forall|g: int|
        0 <= g < e.lasts.len() ==> zeros_worth(w, #[trigger] e.ones[g], |m: int| zero(g, m))
}

/// Whether the left joins are those that the lowering makes: each of an input that may be absent,
/// with what it shares with those before it, and given no condition.
pub(super) open spec fn are_lefts(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
) -> bool {
    &&& e.given.len() == e.lasts.len()
    &&& e.ones.len() == e.lasts.len()
    &&& e.vars.len() == e.first.len()
    &&& forall|g: int|
        0 <= g < e.lasts.len() ==> {
            let (input, given) = #[trigger] e.given[g];
            &&& given@.len() == 0
            &&& e.ones[g] == l.inputs@[input as int]
            &&& link_to(l, events, window, input, given@, before_it(e, g), e.lasts[g])
        }
}

/// What is asked of the inputs of a query: that each is events, detections or a table, each
/// placeholder is one of an input that has to be there, and each equality too.
pub(super) open spec fn inputs_stand(l: Lowering, events: Events) -> bool {
    &&& none_alone(l)
    &&& plain_inputs(l)
    &&& given_apart(l)
    &&& forall|n: int, i: usize|
        0 <= n < l.placeholders.entries().len() && #[trigger] (
        l.placeholders.entries()[n].1.inputs@).contains(i) ==> i < l.inputs@.len()
    &&& forall|m: int|
        0 <= m < events.pairs@.len() ==> {
            let pair = #[trigger] events.pairs@[m];
            pair.left < l.inputs@.len() && pair.right < l.inputs@.len() && !(l.optional@.contains(
                pair.left,
            ) && l.optional@.contains(pair.right))
        }
}

/// That, and that the first inputs are those that have to be there, of which one is events.
pub(super) open spec fn first_stands(l: Lowering, events: Events, first: Chained) -> bool {
    &&& inputs_stand(l, events)
    &&& forall|i: usize|
        i < l.inputs@.len() && !#[trigger] l.optional@.contains(i) ==> is_among(first, i)
    &&& exists|m: int| 0 <= m < first.len() && events_at(l, (#[trigger] first[m]).0 as int)
}

/// Whether an input is among some joins.
pub(super) open spec fn is_among(chain: Chained, i: usize) -> bool {
    exists|m: int| 0 <= m < chain.len() && (#[trigger] chain[m]).0 == i
}

// ---- The left joins are joins with the first inputs
/// What an input that may be absent shares with those before it, it shares with the first inputs.
#[verifier::spinoff_prover]
proof fn lemma_shares_first(l: Lowering, events: Events, window: Option<Window>, e: Lefts, g: int)
    requires
        first_stands(l, events, e.first),
        are_lefts(l, events, window, e),
        0 <= g < e.lasts.len(),
        l.optional@.contains(e.given[g].0),
        e.given[g].0 < l.inputs@.len(),
    ensures
        ({
            let (input, all) = (e.given[g].0, before_it(e, g));
            let taken = inputs_of(e.first, e.first.len() as int);
            &&& forall|n: int|
                0 <= n < l.placeholders.entries().len() ==> shares(
                    (#[trigger] l.placeholders.entries()[n]).1,
                    input,
                    all,
                ) == shares(l.placeholders.entries()[n].1, input, taken)
            &&& forall|m: int|
                0 <= m < events.pairs@.len() ==> ties(#[trigger] events.pairs@[m], input, all)
                    == ties(events.pairs@[m], input, taken) && (events.pairs@[m].right == input
                    ==> all.contains(events.pairs@[m].left) == taken.contains(
                    events.pairs@[m].left,
                ))
        }),
{
    let (input, all) = (e.given[g].0, before_it(e, g));
    let taken = inputs_of(e.first, e.first.len() as int);
    assert forall|k: int| 0 <= k < taken.len() implies all[k] == #[trigger] taken[k] by {}
    assert forall|i: usize|
        i < l.inputs@.len() && !l.optional@.contains(i) implies #[trigger] taken.contains(i) by {
        assert(is_among(e.first, i));
        let m = choose|m: int| 0 <= m < e.first.len() && (#[trigger] e.first[m]).0 == i;
        assert(taken[m] == i);
    }
    assert forall|i: usize| #[trigger] taken.contains(i) implies all.contains(i) by {
        let k = taken.index_of(i);
        assert(all[k] == i);
    }
    assert forall|n: int| 0 <= n < l.placeholders.entries().len() implies shares(
        (#[trigger] l.placeholders.entries()[n]).1,
        input,
        all,
    ) == shares(l.placeholders.entries()[n].1, input, taken) by {
        let found = l.placeholders.entries()[n].1;
        if shares(found, input, taken) {
            let k = choose|k: int|
                0 <= k < taken.len() && found.by@.contains_key(#[trigger] taken[k])
                    && found.by@[taken[k]] != found.by@[input];
            assert(all[k] == taken[k]);
        }
        if shares(found, input, all) {
            assert(super::joins::kept_well(found));
            assert(found.inputs@.to_set().contains(input));
            assert(!super::joins::all_lack(l, found));
            let k = choose|k: int|
                0 <= k < found.inputs@.len() && !l.optional@.contains(#[trigger] found.inputs@[k]);
            let i = found.inputs@[k];
            assert(l.placeholders.entries()[n].1.inputs@.contains(i));
            assert(found.inputs@.to_set().contains(i));
            assert(found.by@.contains_key(i));
            assert(taken.contains(i));
            let m = taken.index_of(i);
            assert(i != input);
            assert(l.placeholders.entries()[n].1.by@[i]
                != l.placeholders.entries()[n].1.by@[input]);
            assert(found.by@.contains_key(taken[m]));
        }
    }
    assert forall|m: int| 0 <= m < events.pairs@.len() implies ties(
        #[trigger] events.pairs@[m],
        input,
        all,
    ) == ties(events.pairs@[m], input, taken) && (events.pairs@[m].right == input ==> all.contains(
        events.pairs@[m].left,
    ) == taken.contains(events.pairs@[m].left)) by {
        let pair = events.pairs@[m];
        if pair.right == input {
            assert(!l.optional@.contains(pair.left));
            assert(taken.contains(pair.left));
        }
        if pair.left == input {
            assert(!l.optional@.contains(pair.right));
            assert(taken.contains(pair.right));
        }
    }
}

/// So its left join is that of the first inputs and it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_link_moves(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    g: int,
)
    requires
        first_stands(l, events, e.first),
        are_lefts(l, events, window, e),
        0 <= g < e.lasts.len(),
        l.optional@.contains(e.given[g].0),
        e.given[g].0 < l.inputs@.len(),
        forall|k: int| 0 <= k < g ==> (#[trigger] e.given[k]).0 < l.inputs@.len(),
    ensures
        link_on(l, events, window, chain_of(e, g), e.first.len() as int, e.lasts[g]),
{
    lemma_shares_first(l, events, window, e, g);
    let (input, all) = (e.given[g].0, before_it(e, g));
    let n = e.first.len() as int;
    let chain = chain_of(e, g);
    let taken = inputs_of(e.first, n);
    assert(inputs_of(chain, n) =~= taken) by {
        assert forall|k: int| 0 <= k < n implies inputs_of(chain, n)[k] == #[trigger] taken[k] by {
            assert(chain[k] == e.first[k]);
        }
    }
    assert(chain[n] == e.given[g]);
    let link = e.lasts[g];
    assert forall|k: int| 0 <= k < taken.len() implies all[k] == #[trigger] taken[k] by {}
    let place = choose|m: int| 0 <= m < n && events_at(l, (#[trigger] e.first[m]).0 as int);
    assert(taken[place] == e.first[place].0);
    assert forall|key: (Term, Term)|
        of_window(l, input, all, key) == #[trigger] of_window(l, input, taken, key) by {
        if of_window(l, input, all, key) {
            let k = choose|k: int|
                0 <= k < all.len() && may_time(l, (#[trigger] all[k]) as int) && (forall|m: int|
                    0 <= m < k ==> !events_at(l, #[trigger] all[m] as int)) && reads(
                    key.0,
                    read_term(l, all[k] as int, "$ws"@, Ctx::Above),
                ) && reads(key.1, read_term(l, input as int, "$ws"@, Ctx::Above));
            assert(all[place] == taken[place]);
            assert(k <= place);
            assert(taken[k] == all[k]);
            assert forall|m: int| 0 <= m < k implies !events_at(l, #[trigger] taken[m] as int) by {
                assert(all[m] == taken[m]);
            }
        }
        if of_window(l, input, taken, key) {
            let k = choose|k: int|
                0 <= k < taken.len() && may_time(l, (#[trigger] taken[k]) as int) && (forall|m: int|

                    0 <= m < k ==> !events_at(l, #[trigger] taken[m] as int)) && reads(
                    key.0,
                    read_term(l, taken[k] as int, "$ws"@, Ctx::Above),
                ) && reads(key.1, read_term(l, input as int, "$ws"@, Ctx::Above));
            assert(all[k] == taken[k]);
            assert forall|m: int| 0 <= m < k implies !events_at(l, #[trigger] all[m] as int) by {
                assert(all[m] == taken[m]);
            }
        }
    }
    assert(keys_said(l, events, window, input, taken, link.keys)) by {
        lemma_keys_move(l, events, window, input, all, taken, link.keys, place);
    }
    assert(tests_said(l, window, input, taken, chain[n].1@, link.tests)) by {
        assert forall|m: int| 0 <= m < all.len() implies !entity_with(
            l,
            input,
            #[trigger] all[m],
        ) by {
            if m < n {
                assert(all[m] == taken[m]);
            } else {
                assert(all[m] == e.given[m - n].0);
            }
            lemma_no_entity(l, input, all[m]);
        }
    }
}

/// No entity is among plain inputs.
proof fn lemma_no_entity(l: Lowering, a: usize, b: usize)
    requires
        plain_inputs(l),
    ensures
        !entity_with(l, a, b),
{
    if a < l.inputs@.len() {
        assert(events_at(l, a as int) || l.inputs@[a as int].source is Table);
    }
    if b < l.inputs@.len() {
        assert(events_at(l, b as int) || l.inputs@[b as int].source is Table);
    }
}

/// Keys said of more inputs are those of the first of them, where the same is shared with those.
#[verifier::spinoff_prover]
proof fn lemma_keys_move(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: usize,
    all: Seq<usize>,
    taken: Seq<usize>,
    keys: Seq<(Term, Term)>,
    place: int,
)
    requires
        keys_said(l, events, window, input, all, keys),
        forall|n: int|
            0 <= n < l.placeholders.entries().len() ==> shares(
                (#[trigger] l.placeholders.entries()[n]).1,
                input,
                all,
            ) == shares(l.placeholders.entries()[n].1, input, taken),
        forall|m: int|
            0 <= m < events.pairs@.len() ==> ties(#[trigger] events.pairs@[m], input, all) == ties(
                events.pairs@[m],
                input,
                taken,
            ) && (events.pairs@[m].right == input ==> all.contains(events.pairs@[m].left)
                == taken.contains(events.pairs@[m].left)),
        forall|key: (Term, Term)|
            of_window(l, input, all, key) == #[trigger] of_window(l, input, taken, key),
        0 <= place < taken.len(),
        place < all.len() && all[place] == taken[place],
        events_at(l, taken[place] as int),
    ensures
        keys_said(l, events, window, input, taken, keys),
{
    hide(of_window);
    hide(shares);
    hide(is_column);
    assert forall|k: int| 0 <= k < keys.len() implies by_placeholder(
        l,
        input,
        taken,
        #[trigger] keys[k],
    ) || of_pair(events, input, taken, keys[k]) || (window matches Some(w) && in_blocks(w)
        && of_window(l, input, taken, keys[k])) by {
        let key = keys[k];
        if by_placeholder(l, input, all, key) {
            let n = choose|n: int|
                0 <= n < l.placeholders.entries().len() && shares(
                    (#[trigger] l.placeholders.entries()[n]).1,
                    input,
                    all,
                ) && is_column(l, l.placeholders.entries()[n].0@, key);
            assert(shares(l.placeholders.entries()[n].1, input, taken));
        } else if of_pair(events, input, all, key) {
            let n = choose|n: int|
                0 <= n < events.pairs@.len() && ties(#[trigger] events.pairs@[n], input, all)
                    && is_turned(events.pairs@[n], input, all, key);
            assert(ties(events.pairs@[n], input, taken));
            assert(is_turned(events.pairs@[n], input, taken, key));
        } else {
            assert(of_window(l, input, taken, key));
        }
    }
    assert forall|n: int|
        0 <= n < events.pairs@.len() && ties(
            #[trigger] events.pairs@[n],
            input,
            taken,
        ) implies exists|k: int|
        0 <= k < keys.len() && is_turned(events.pairs@[n], input, taken, #[trigger] keys[k]) by {
        assert(ties(events.pairs@[n], input, all));
        let k = choose|k: int|
            0 <= k < keys.len() && is_turned(events.pairs@[n], input, all, #[trigger] keys[k]);
        assert(is_turned(events.pairs@[n], input, taken, keys[k]));
    }
    if (window matches Some(w) && in_blocks(w)) && events_at(l, input as int) {
        assert(events_at(l, all[place] as int));
        let k = choose|k: int| 0 <= k < keys.len() && of_window(l, input, all, #[trigger] keys[k]);
        assert(of_window(l, input, taken, keys[k]));
    }
}

// ---- The rows on the left
/// Whether a row shows the first inputs as the row of some picks does: with their columns, with
/// each placeholder that it has, and beside the same events.
pub(super) open spec fn shows_first(
    inputs: Seq<Input>,
    vars: Seq<Text>,
    a: Tuple,
    p: Picks,
    t: Tuple,
    q: Picks,
) -> bool {
    &&& forall|k: int| 0 <= k < inputs.len() ==> shows(#[trigger] inputs[k], t.row, a.row)
    &&& forall|name: Text| #[trigger]
        of_placeholder(name) && !(value_at(a.row, name) is Missing) ==> value_at(t.row, name)
            == value_at(a.row, name)
    &&& forall|k: int|
        0 <= k < vars.len() ==> q.dom().contains(#[trigger] vars[k]) && q[vars[k]] == p[vars[k]]
}

/// Whether it does so of some row of picks.
pub(super) open spec fn shows_some(
    inputs: Seq<Input>,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    t: Tuple,
    q: Picks,
) -> bool {
    exists|a: Tuple, p: Picks| #[trigger]
        joint(vars, own, vars.len() as int)(a, p) && #[trigger] shows_first(
            inputs,
            vars,
            a,
            p,
            t,
            q,
        )
}

/// Whether the inputs that may be absent have names and rows of their own beside the first.
pub(super) open spec fn lefts_apart(
    l: Lowering,
    e: Lefts,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
) -> bool {
    forall|g: int|
        0 <= g < e.lasts.len() ==> {
            &&& named_apart(inputs_at(l, #[trigger] chain_of(e, g)))
            &&& rows_apart(
                inputs_at(l, chain_of(e, g)),
                rows_with(e.first.len() as int, own, theirs, g),
            )
            &&& vars_with(e, g).no_duplicates()
            &&& e.ones[g] == input_at(l, chain_of(e, g), e.first.len() as int)
        }
}

/// A row that has an event more, or the zeros of one, shows the first inputs as it did.
#[verifier::spinoff_prover]
proof fn lemma_shows_more(
    l: Lowering,
    e: Lefts,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int) -> Value,
    g: int,
    a: Tuple,
    p: Picks,
    t: Tuple,
    q: Picks,
)
    requires
        lefts_apart(l, e, own, theirs),
        0 <= g < e.lasts.len(),
        e.vars.len() == e.first.len(),
        shows_first(inputs_at(l, e.first), e.vars, a, p, t, q),
    ensures
        forall|u: Tuple, b: Bound| #[trigger]
            theirs(g, u, b) ==> shows_first(
                inputs_at(l, e.first),
                e.vars,
                a,
                p,
                as_one(t, u, Clash::Left),
                q.insert(e.lasts[g].var, b),
            ),
        forall|r: Tuple| #[trigger]
            is_filled(e.ones[g], zero, t, r) ==> shows_first(
                inputs_at(l, e.first),
                e.vars,
                a,
                p,
                r,
                q,
            ),
{
    let n = e.first.len() as int;
    let firsts = inputs_at(l, e.first);
    let inputs = inputs_at(l, chain_of(e, g));
    let rows = rows_with(n, own, theirs, g);
    assert(chain_of(e, g)[n] == e.given[g]);
    assert(inputs[n] == e.ones[g]);
    assert forall|k: int| 0 <= k < n implies inputs[k] == #[trigger] firsts[k] by {
        assert(chain_of(e, g)[k] == e.first[k]);
    }
    assert forall|u: Tuple, b: Bound| #[trigger] theirs(g, u, b) implies shows_first(
        firsts,
        e.vars,
        a,
        p,
        as_one(t, u, Clash::Left),
        q.insert(e.lasts[g].var, b),
    ) by {
        let r = as_one(t, u, Clash::Left);
        assert(rows(n, u, b));
        assert forall|k: int| 0 <= k < firsts.len() implies shows(
            #[trigger] firsts[k],
            r.row,
            a.row,
        ) by {
            assert(shows(firsts[k], t.row, a.row));
            assert forall|name: Text| #[trigger]
                holds(r.row, above(firsts[k], name)) == holds(a.row, above(firsts[k], name))
                    && value_at(r.row, above(firsts[k], name)) == value_at(
                    a.row,
                    above(firsts[k], name),
                ) by {
                let full = above(inputs[k], name);
                lemma_pair_columns(t.row, u.row, Clash::Left, full);
                if holds(u.row, full) {
                    if of_placeholder(full) {
                        lemma_not_above(inputs[k], name, full);
                    }
                    let of = choose|of: Text| full == #[trigger] above(inputs[n], of);
                    lemma_above_apart(inputs, k, n, name, of);
                }
                lemma_not_there(u.row, full);
                assert(holds(t.row, above(firsts[k], name)) == holds(
                    a.row,
                    above(firsts[k], name),
                ));
            }
        }
        assert forall|name: Text| #[trigger]
            of_placeholder(name) && !(value_at(a.row, name) is Missing) implies value_at(
            r.row,
            name,
        ) == value_at(a.row, name) by {
            lemma_pair_columns(t.row, u.row, Clash::Left, name);
        }
        let vars = vars_with(e, g);
        assert forall|k: int| 0 <= k < e.vars.len() implies q.insert(
            e.lasts[g].var,
            b,
        ).dom().contains(#[trigger] e.vars[k]) && q.insert(e.lasts[g].var, b)[e.vars[k]]
            == p[e.vars[k]] by {
            assert(vars[k] == e.vars[k] && vars[n] == e.lasts[g].var);
        }
    }
    assert forall|r: Tuple| #[trigger] is_filled(e.ones[g], zero, t, r) implies shows_first(
        firsts,
        e.vars,
        a,
        p,
        r,
        q,
    ) by {
        let of = e.ones[g];
        assert forall|k: int| 0 <= k < firsts.len() implies shows(
            #[trigger] firsts[k],
            r.row,
            a.row,
        ) by {
            assert(shows(firsts[k], t.row, a.row));
            assert forall|name: Text| #[trigger]
                holds(r.row, above(firsts[k], name)) == holds(a.row, above(firsts[k], name))
                    && value_at(r.row, above(firsts[k], name)) == value_at(
                    a.row,
                    above(firsts[k], name),
                ) by {
                let full = above(firsts[k], name);
                assert(holds(t.row, above(firsts[k], name)) == holds(
                    a.row,
                    above(firsts[k], name),
                ));
                if value_at(r.row, full) != value_at(t.row, full) || holds(r.row, full) != holds(
                    t.row,
                    full,
                ) {
                    let i = choose|i: int|
                        0 <= i < of.zeros@.len() && above(of, (#[trigger] of.zeros@[i]).0@) == full;
                    lemma_above_apart(inputs, k, n, name, of.zeros@[i].0@);
                }
            }
        }
        assert forall|name: Text| #[trigger]
            of_placeholder(name) && !(value_at(a.row, name) is Missing) implies value_at(
            r.row,
            name,
        ) == value_at(a.row, name) by {
            if value_at(r.row, name) != value_at(t.row, name) {
                let i = choose|i: int|
                    0 <= i < of.zeros@.len() && above(of, (#[trigger] of.zeros@[i]).0@) == name;
                assert(inputs[n].shown@.len() > 0 ==> inputs[n].shown@[0] != '$');
                lemma_not_above(of, of.zeros@[i].0@, name);
            }
        }
    }
}

/// Each row on the left of a left join shows the first inputs, with or without the others.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_first_shown(
    l: Lowering,
    e: Lefts,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int, int) -> Value,
    g: int,
    is_first: spec_fn(Tuple, Picks) -> bool,
    t: Tuple,
    q: Picks,
)
    requires
        lefts_apart(l, e, own, theirs),
        e.first.len() > 0,
        e.vars.len() == e.first.len(),
        0 <= g <= e.lasts.len(),
        e.lasts.len() > 0,
        forall|t: Tuple, p: Picks| #[trigger]
            is_first(t, p) ==> joint(e.vars, own, e.vars.len() as int)(t, p),
        left_joint(is_first, vars_of(e.lasts), e.ones, zero, theirs, g)(t, q),
    ensures
        shows_some(inputs_at(l, e.first), e.vars, own, t, q),
    decreases g,
{
    let firsts = inputs_at(l, e.first);
    let n = e.first.len() as int;
    if g <= 0 {
        assert(chain_of(e, 0).len() == n + 1);
        assert(joint(e.vars, own, n)(t, q));
        lemma_picks_have(l, e, own, theirs, t, q);
        assert(shows_first(firsts, e.vars, t, q, t, q));
    } else {
        let before = left_joint(is_first, vars_of(e.lasts), e.ones, zero, theirs, g - 1);
        let var = vars_of(e.lasts)[g - 1];
        let ones = |u: Tuple, b: Bound| theirs(g - 1, u, b);
        let fill = |i: int| zero(g - 1, i);
        let low = choose|low: Tuple| #[trigger]
            left_row(before, ones, var)(low, q) && #[trigger] is_filled(
                e.ones[g - 1],
                fill,
                low,
                t,
            );
        if before(low, q) {
            lemma_first_shown(l, e, own, theirs, zero, g - 1, is_first, low, q);
            let (a, p) = choose|a: Tuple, p: Picks| #[trigger]
                joint(e.vars, own, e.vars.len() as int)(a, p) && #[trigger] shows_first(
                    firsts,
                    e.vars,
                    a,
                    p,
                    low,
                    q,
                );
            lemma_shows_more(l, e, own, theirs, fill, g - 1, a, p, low, q);
            assert(shows_first(firsts, e.vars, a, p, t, q));
        } else {
            let (r, q0, u, b) = choose|r: Tuple, q0: Picks, u: Tuple, b: Bound|
                low == #[trigger] as_one(r, u, Clash::Left) && q == #[trigger] q0.insert(var, b)
                    && before(r, q0) && ones(u, b);
            lemma_first_shown(l, e, own, theirs, zero, g - 1, is_first, r, q0);
            let (a, p) = choose|a: Tuple, p: Picks| #[trigger]
                joint(e.vars, own, e.vars.len() as int)(a, p) && #[trigger] shows_first(
                    firsts,
                    e.vars,
                    a,
                    p,
                    r,
                    q0,
                );
            lemma_shows_more(l, e, own, theirs, fill, g - 1, a, p, r, q0);
            assert(theirs(g - 1, u, b));
            assert(shows_first(firsts, e.vars, a, p, low, q));
            lemma_shows_more(l, e, own, theirs, fill, g - 1, a, p, low, q);
            assert(shows_first(firsts, e.vars, a, p, t, q));
        }
    }
}

/// Some picks have an event of each of their variables.
proof fn lemma_picks_have(
    l: Lowering,
    e: Lefts,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    t: Tuple,
    p: Picks,
)
    requires
        lefts_apart(l, e, own, theirs),
        e.lasts.len() > 0,
        e.first.len() > 0,
        e.vars.len() == e.first.len(),
        joint(e.vars, own, e.vars.len() as int)(t, p),
    ensures
        forall|k: int| 0 <= k < e.vars.len() ==> p.dom().contains(#[trigger] e.vars[k]),
{
    let n = e.first.len() as int;
    let inputs = inputs_at(l, chain_of(e, 0));
    let (vars, rows) = (vars_with(e, 0), rows_with(n, own, theirs, 0));
    lemma_joint_first(e.vars, vars, own, rows, n, t, p);
    let all = lemma_joint_rows(inputs, vars, rows, n, t, p);
    assert forall|k: int| 0 <= k < e.vars.len() implies p.dom().contains(#[trigger] e.vars[k]) by {
        assert(super::joint::row_of_pick(vars, rows, all, p, k));
        assert(vars[k] == e.vars[k]);
    }
}

/// The row of the first picks is that of them among more variables.
proof fn lemma_joint_first(
    less: Seq<Text>,
    more: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    all: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
    t: Tuple,
    p: Picks,
)
    requires
        0 < n <= less.len() <= more.len(),
        forall|k: int| 0 <= k < n ==> less[k] == more[k],
        forall|k: int, u: Tuple, b: Bound| 0 <= k < n && #[trigger] own(k, u, b) ==> all(k, u, b),
        joint(less, own, n)(t, p),
    ensures
        joint(more, all, n)(t, p),
    decreases n,
{
    if n <= 1 {
        let b = choose|b: Bound| #[trigger]
            own(0, t, b) && p == Map::<Text, Bound>::empty().insert(less[0], b);
        assert(all(0, t, b));
    } else {
        let ones = |u: Tuple, b: Bound| own(n - 1, u, b);
        let others = |u: Tuple, b: Bound| all(n - 1, u, b);
        let left = joint(less, own, n - 1);
        assert(joined_row(left, ones, less[n - 1])(t, p));
        let (a, q, u, b) = choose|a: Tuple, q: Picks, u: Tuple, b: Bound|
            t == #[trigger] as_one(a, u, Clash::Left) && p == #[trigger] q.insert(less[n - 1], b)
                && left(a, q) && ones(u, b);
        lemma_joint_first(less, more, own, all, n - 1, a, q);
        assert(own(n - 1, u, b));
        assert(others(u, b));
        assert(joined_row(joint(more, all, n - 1), others, more[n - 1])(t, p));
    }
}

/// A row that shows the first inputs stands on the left of a join as the row of their picks.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_shown_stands(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    g: int,
    t: Tuple,
    q: Picks,
)
    requires
        0 <= g < e.lasts.len(),
        e.first.len() > 0,
        e.vars.len() == e.first.len(),
        all_told(
            l,
            events,
            window,
            chain_of(e, g),
            vars_with(e, g),
            w,
            s,
            rows_with(e.first.len() as int, own, theirs, g),
            e.said[g],
        ),
        shows_some(inputs_at(l, e.first), e.vars, own, t, q),
    ensures
        stands_left(
            l,
            chain_of(e, g),
            vars_with(e, g),
            rows_with(e.first.len() as int, own, theirs, g),
            e.said[g],
            e.first.len() as int,
            t,
            q,
        ),
{
    hide(all_told);
    let n = e.first.len() as int;
    let firsts = inputs_at(l, e.first);
    let (chain, vars, rows) = (chain_of(e, g), vars_with(e, g), rows_with(n, own, theirs, g));
    let x = e.said[g];
    let (a, p) = choose|a: Tuple, p: Picks| #[trigger]
        joint(e.vars, own, e.vars.len() as int)(a, p) && #[trigger] shows_first(
            firsts,
            e.vars,
            a,
            p,
            t,
            q,
        );
    lemma_joint_first(e.vars, vars, own, rows, n, a, p);
    let of = lemma_left(l, events, window, chain, vars, w, s, rows, x, n, a, p);
    assert forall|k: int| 0 <= k < n implies rows(k, #[trigger] of[k], q[vars[k]]) && shows(
        input_at(l, chain, k),
        t.row,
        of[k].row,
    ) && q.dom().contains(vars[k]) by {
        assert(vars[k] == e.vars[k]);
        assert(chain[k] == e.first[k]);
        assert(firsts[k] == input_at(l, chain, k));
        assert(shows(firsts[k], t.row, a.row));
        assert(rows(k, of[k], p[vars[k]]));
        assert(shows(input_at(l, chain, k), a.row, of[k].row));
    }
    assert forall|m: int, k: int|
        0 <= m < l.placeholders.entries().len() && #[trigger] is_first(l, chain, m, k) && k
            < n implies value_at(t.row, mark(l, m)) == one((x.held)(m, k, q[vars[k]])) && !(
    value_at(t.row, mark(l, m)) is Missing) by {
        assert(vars[k] == e.vars[k]);
        let name = mark(l, m);
        assert("$ph."@ =~= name.subrange(0, "$ph."@.len() as int));
        assert(of_placeholder(name));
    }
    assert(shows_left(l, chain, vars, rows, x, n, t, q, of));
}

// ---- What the left joins let through
/// What is asked of each left join: what `linked` asks of the joins of the first inputs and it.
pub(super) open spec fn all_lefts_told(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
) -> bool {
    forall|g: int|
        0 <= g < e.lasts.len() ==> l.optional@.contains((#[trigger] e.given[g]).0) && all_told(
            l,
            events,
            window,
            chain_of(e, g),
            vars_with(e, g),
            w,
            s,
            rows_with(e.first.len() as int, own, theirs, g),
            e.said[g],
        )
}

/// Whether an event that may be absent may stand beside those that have to be there.
pub(super) open spec fn may_stand(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
) -> spec_fn(int, Picks) -> bool {
    |g: int, p: Picks|
        may_join(l, events, window, chain_of(e, g), vars_with(e, g), w, e.said[g])(
            e.first.len() as int,
            p,
        )
}

/// What is told of the left joins says that the inputs are apart.
proof fn lemma_told_apart(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
)
    requires
        are_lefts(l, events, window, e),
        all_lefts_told(l, events, window, e, w, s, own, theirs),
    ensures
        lefts_apart(l, e, own, theirs),
{
    assert forall|g: int| 0 <= g < e.lasts.len() implies {
        &&& named_apart(inputs_at(l, #[trigger] chain_of(e, g)))
        &&& rows_apart(
            inputs_at(l, chain_of(e, g)),
            rows_with(e.first.len() as int, own, theirs, g),
        )
        &&& vars_with(e, g).no_duplicates()
        &&& e.ones[g] == input_at(l, chain_of(e, g), e.first.len() as int)
    } by {
        assert(e.ones[g] == l.inputs@[e.given[g].0 as int]);
        assert(chain_of(e, g)[e.first.len() as int] == e.given[g]);
    }
}

/// What the keys and tests of one left join say of the rows before it.
#[verifier::spinoff_prover]
proof fn lemma_one_left(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int, int) -> Value,
    is_first: spec_fn(Tuple, Picks) -> bool,
    g: int,
)
    requires
        first_stands(l, events, e.first),
        are_lefts(l, events, window, e),
        all_lefts_told(l, events, window, e, w, s, own, theirs),
        0 <= g < e.lasts.len(),
        link_read(e.lasts[g]),
        forall|t: Tuple, p: Picks| #[trigger]
            is_first(t, p) ==> joint(e.vars, own, e.vars.len() as int)(t, p),
    ensures
        link_tells(
            w,
            e.lasts[g].keys,
            e.lasts[g].tests,
            s,
            left_joint(is_first, vars_of(e.lasts), e.ones, zero, theirs, g),
            |u: Tuple, b: Bound| theirs(g, u, b),
        ),
        forall|start: Value| #[trigger]
            starts_told(
                l,
                window,
                chain_of(e, g),
                rows_with(e.first.len() as int, own, theirs, g),
                start,
            ) ==> link_told(
                w,
                e.lasts[g].keys,
                e.lasts[g].tests,
                s,
                left_joint(is_first, vars_of(e.lasts), e.ones, zero, theirs, g),
                |u: Tuple, b: Bound| theirs(g, u, b),
                e.lasts[g].var,
                |p: Picks| may_stand(l, events, window, e, w)(g, p),
            ),
{
    let n = e.first.len() as int;
    let (chain, vars, rows) = (chain_of(e, g), vars_with(e, g), rows_with(n, own, theirs, g));
    let is_left = left_joint(is_first, vars_of(e.lasts), e.ones, zero, theirs, g);
    lemma_told_apart(l, events, window, e, w, s, own, theirs);
    assert(l.optional@.contains(e.given[g].0));
    assert forall|k: int| 0 <= k <= g implies (#[trigger] e.given[k]).0 < l.inputs@.len() by {
        assert(chain_of(e, k)[n] == e.given[k]);
    }
    assert(chain[n] == e.given[g]);
    lemma_link_moves(l, events, window, e, g);
    assert(n > 0) by {
        assert(exists|m: int| 0 <= m < n && events_at(l, (#[trigger] e.first[m]).0 as int));
    }
    assert forall|t: Tuple, p: Picks| #[trigger] is_left(t, p) implies stands_left(
        l,
        chain,
        vars,
        rows,
        e.said[g],
        n,
        t,
        p,
    ) by {
        lemma_first_shown(l, e, own, theirs, zero, g, is_first, t, p);
        lemma_shown_stands(l, events, window, e, w, s, own, theirs, g, t, p);
    }
    lemma_left_told(l, events, window, chain, vars, w, s, rows, e.said[g], n, e.lasts[g], is_left);
    assert((|u: Tuple, b: Bound| rows(n, u, b)) =~= (|u: Tuple, b: Bound| theirs(g, u, b)));
    assert((|p: Picks| may_join(l, events, window, chain, vars, w, e.said[g])(n, p)) =~= (|p: Picks|

        may_stand(l, events, window, e, w)(g, p)));
}

/// The keys and tests of each left join are told, with no window in `match` or of the rows in one
/// window: an event that may be absent is joined with those that have to be there where it may
/// stand beside them, whichever others that may be absent are there.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lefts_told(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int, int) -> Value,
    start: Value,
)
    requires
        first_stands(l, events, e.first),
        are_lefts(l, events, window, e),
        all_lefts_told(l, events, window, e, w, s, own, theirs),
        forall|g: int| 0 <= g < e.lasts.len() ==> link_read(#[trigger] e.lasts[g]),
        forall|g: int|
            0 <= g < e.lasts.len() ==> starts_told(
                l,
                window,
                #[trigger] chain_of(e, g),
                rows_with(e.first.len() as int, own, theirs, g),
                start,
            ),
        zeros_told(w, e, zero),
    ensures
        lefts_told(
            w,
            joint(e.vars, own, e.vars.len() as int),
            e.lasts,
            e.ones,
            zero,
            s,
            theirs,
            may_stand(l, events, window, e, w),
        ),
{
    let is_first = joint(e.vars, own, e.vars.len() as int);
    let with = may_stand(l, events, window, e, w);
    assert forall|g: int| 0 <= g < e.lasts.len() implies zeros_worth(
        w,
        e.ones[g],
        |m: int| zero(g, m),
    ) && link_told(
        w,
        (#[trigger] e.lasts[g]).keys,
        e.lasts[g].tests,
        s,
        left_joint(is_first, vars_of(e.lasts), e.ones, zero, theirs, g),
        |u: Tuple, b: Bound| theirs(g, u, b),
        e.lasts[g].var,
        |p: Picks| with(g, p),
    ) by {
        lemma_one_left(l, events, window, e, w, s, own, theirs, zero, is_first, g);
        assert(starts_told(
            l,
            window,
            chain_of(e, g),
            rows_with(e.first.len() as int, own, theirs, g),
            start,
        ));
        assert(zeros_worth(w, e.ones[g], |m: int| zero(g, m)));
    }
}

// ---- In one window
/// The first of the inputs that is events, whose start a left join compares.
pub(super) open spec fn starts_first(l: Lowering, first: Chained, k: int) -> bool {
    &&& 0 <= k < first.len()
    &&& events_at(l, first[k].0 as int)
    &&& forall|m: int| 0 <= m < k ==> !events_at(l, (#[trigger] first[m]).0 as int)
}

/// Whether a row has the start of a window in the column of an input.
pub(super) open spec fn starts_at(one: Input, start: int, t: Tuple) -> bool {
    value_at(t.row, above(one, "$ws"@)) == Value::Time(start)
}

/// Whether the row of an input that may be absent is in a window, as each of a table is.
pub(super) open spec fn is_within(l: Lowering, e: Lefts, start: int) -> spec_fn(
    int,
    Tuple,
) -> bool {
    |g: int, u: Tuple| events_at(l, e.given[g].0 as int) ==> starts_at(e.ones[g], start, u)
}

/// Whether each row of events has the start of some window.
pub(super) open spec fn all_started(
    l: Lowering,
    e: Lefts,
    k: int,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
) -> bool {
    &&& forall|u: Tuple, b: Bound| #[trigger]
        own(k, u, b) ==> value_at(u.row, above(input_at(l, e.first, k), "$ws"@)) is Time
    &&& forall|g: int, u: Tuple, b: Bound| #[trigger]
        theirs(g, u, b) && 0 <= g < e.lasts.len() && events_at(l, e.given[g].0 as int) ==> value_at(
            u.row,
            above(e.ones[g], "$ws"@),
        ) is Time
}

/// What a left join lets through is in the window of the row on its left: the start is a key.
#[verifier::spinoff_prover]
proof fn lemma_left_window(
    l: Lowering,
    events: Events,
    of: Window,
    e: Lefts,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    k: int,
    g: int,
    start: int,
    t: Tuple,
    u: Tuple,
    b: Bound,
)
    requires
        in_blocks(of),
        l.inputs@.len() > 1,
        forall|i: int| 0 <= i < e.first.len() ==> (#[trigger] e.first[i]).0 < l.inputs@.len(),
        starts_first(l, e.first, k),
        0 <= g < e.lasts.len(),
        e.given[g].0 < l.inputs@.len(),
        e.ones[g] == l.inputs@[e.given[g].0 as int],
        link_on(l, events, Some(of), chain_of(e, g), e.first.len() as int, e.lasts[g]),
        link_read(e.lasts[g]),
        events_at(l, e.given[g].0 as int),
        all_started(l, e, k, own, theirs),
        theirs(g, u, b),
        starts_at(input_at(l, e.first, k), start, t),
        pass(w, e.lasts[g].keys, e.lasts[g].tests, s, t.row, u.row),
        plain_inputs(l),
    ensures
        starts_at(e.ones[g], start, u),
{
    let n = e.first.len() as int;
    let chain = chain_of(e, g);
    let link = e.lasts[g];
    let taken = inputs_of(chain, n);
    assert(chain[n] == e.given[g]);
    assert(chain[k] == e.first[k]);
    assert(taken[k] == e.first[k].0);
    let input = e.given[g].0;
    assert(events_at(l, taken[k] as int));
    let j = choose|j: int|
        0 <= j < link.keys.len() && of_window(l, input, taken, #[trigger] link.keys[j]);
    let key = link.keys[j];
    let o = choose|o: int|
        0 <= o < taken.len() && may_time(l, (#[trigger] taken[o]) as int) && (forall|m: int|
            0 <= m < o ==> !events_at(l, #[trigger] taken[m] as int)) && reads(
            key.0,
            read_term(l, taken[o] as int, "$ws"@, Ctx::Above),
        ) && reads(key.1, read_term(l, input as int, "$ws"@, Ctx::Above));
    assert(chain[o] == e.first[o]);
    assert(taken[o] == e.first[o].0);
    assert(o == k) by {
        let c = e.first[o].0 as int;
        assert(l.inputs@[c].source is Table || events_at(l, c));
        if k < o {
            assert(!events_at(l, taken[k] as int));
        }
        if o < k {
            assert(!events_at(l, e.first[o].0 as int));
        }
    }
    let (one, last) = (above(input_at(l, e.first, k), "$ws"@), above(e.ones[g], "$ws"@));
    lemma_carried_name(l, e.first[k].0 as int, "$ws"@);
    lemma_carried_name(l, input as int, "$ws"@);
    let (y, z) = (Scope { row: t.row, ..s }, Scope { row: u.row, ..s });
    let to = value_at(u.row, last);
    lemma_column_at(t.row, one);
    lemma_column_at(u.row, last);
    lemma_field_gives(w, key.0, one, y);
    lemma_field_gives(w, key.1, last, z);
    lemma_worth_is(w, key.0, y, Value::Time(start));
    lemma_worth_is(w, key.1, z, to);
    let (left, right) = (
        key_values(w, link.keys, true, t.row, s),
        key_values(w, link.keys, false, u.row, s),
    );
    assert(as_keys(left)[j] == as_keys(right)[j]);
    assert(left[j] == Value::Time(start) && right[j] == to);
}

/// A row that has an event more, or its zeros, has the start that it had.
proof fn lemma_start_stays(
    l: Lowering,
    e: Lefts,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int) -> Value,
    k: int,
    g: int,
    t: Tuple,
)
    requires
        lefts_apart(l, e, own, theirs),
        0 <= g < e.lasts.len(),
        0 <= k < e.first.len(),
    ensures
        ({
            let one = above(input_at(l, e.first, k), "$ws"@);
            &&& forall|u: Tuple, b: Bound| #[trigger]
                theirs(g, u, b) ==> value_at(as_one(t, u, Clash::Left).row, one) == value_at(
                    t.row,
                    one,
                )
            &&& forall|r: Tuple| #[trigger]
                is_filled(e.ones[g], zero, t, r) ==> value_at(r.row, one) == value_at(t.row, one)
        }),
{
    let n = e.first.len() as int;
    let chain = chain_of(e, g);
    let inputs = inputs_at(l, chain);
    let rows = rows_with(n, own, theirs, g);
    let input = input_at(l, e.first, k);
    let one = above(input, "$ws"@);
    assert(chain[k] == e.first[k]);
    assert(inputs[k] == input && inputs[n] == e.ones[g]);
    assert forall|u: Tuple, b: Bound| #[trigger] theirs(g, u, b) implies value_at(
        as_one(t, u, Clash::Left).row,
        one,
    ) == value_at(t.row, one) by {
        assert(rows(n, u, b));
        lemma_pair_columns(t.row, u.row, Clash::Left, one);
        if holds(u.row, one) {
            if of_placeholder(one) {
                lemma_not_above(inputs[k], "$ws"@, one);
            }
            let of = choose|of: Text| one == #[trigger] above(inputs[n], of);
            lemma_above_apart(inputs, k, n, "$ws"@, of);
        }
        lemma_not_there(u.row, one);
    }
    assert forall|r: Tuple| #[trigger] is_filled(e.ones[g], zero, t, r) implies value_at(r.row, one)
        == value_at(t.row, one) by {
        if value_at(r.row, one) != value_at(t.row, one) {
            let of = e.ones[g];
            let i = choose|i: int|
                0 <= i < of.zeros@.len() && above(of, (#[trigger] of.zeros@[i]).0@) == one;
            lemma_above_apart(inputs, k, n, "$ws"@, of.zeros@[i].0@);
        }
    }
}

/// A row of the left joins has the start that the row of the first joins had.
pub(super) proof fn lemma_start_first(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    e: Lefts,
    w: World,
    s: Scope,
    any: spec_fn(int, Tuple, Bound) -> bool,
    any_last: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int, int) -> Value,
    any_first: spec_fn(Tuple, Picks) -> bool,
    k: int,
    g: int,
    t: Tuple,
    q: Picks,
) -> (r: (Tuple, Picks))
    requires
        are_lefts(l, events, window, e),
        all_lefts_told(l, events, window, e, w, s, any, any_last),
        0 <= k < e.first.len(),
        0 <= g <= e.lasts.len(),
        left_joint(any_first, vars_of(e.lasts), e.ones, zero, any_last, g)(t, q),
    ensures
        any_first(r.0, r.1),
        value_at(t.row, above(input_at(l, e.first, k), "$ws"@)) == value_at(
            r.0.row,
            above(input_at(l, e.first, k), "$ws"@),
        ),
    decreases g,
{
    if g == 0 {
        (t, q)
    } else {
        let before = left_joint(any_first, vars_of(e.lasts), e.ones, zero, any_last, g - 1);
        let last = |u: Tuple, b: Bound| any_last(g - 1, u, b);
        let fill = |m: int| zero(g - 1, m);
        let var = vars_of(e.lasts)[g - 1];
        lemma_told_apart(l, events, window, e, w, s, any, any_last);
        let low = choose|low: Tuple| #[trigger]
            left_row(before, last, var)(low, q) && #[trigger] is_filled(
                e.ones[g - 1],
                fill,
                low,
                t,
            );
        lemma_start_stays(l, e, any, any_last, fill, k, g - 1, low);
        if before(low, q) {
            lemma_start_first(
                l,
                events,
                window,
                e,
                w,
                s,
                any,
                any_last,
                zero,
                any_first,
                k,
                g - 1,
                low,
                q,
            )
        } else {
            let (a, o, u, b) = choose|a: Tuple, o: Picks, u: Tuple, b: Bound|
                low == #[trigger] as_one(a, u, Clash::Left) && q == #[trigger] o.insert(var, b)
                    && before(a, o) && last(u, b);
            lemma_start_stays(l, e, any, any_last, fill, k, g - 1, a);
            assert(any_last(g - 1, u, b));
            lemma_start_first(
                l,
                events,
                window,
                e,
                w,
                s,
                any,
                any_last,
                zero,
                any_first,
                k,
                g - 1,
                a,
                o,
            )
        }
    }
}

/// The left joins with the windows of `match`, of blocks or hops: each joins an event that may be
/// absent to the rows of its own window alone, whether or not others are there. That each input
/// gives its variable's events of the window is asked ([`gives_inside`]).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lefts_inside(
    l: Lowering,
    events: Events,
    of: Window,
    e: Lefts,
    w: World,
    s: Scope,
    any: spec_fn(int, Tuple, Bound) -> bool,
    any_last: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int, int) -> Value,
    given: spec_fn(Text) -> Seq<Bound>,
    k: int,
    start: int,
)
    requires
        in_blocks(of),
        first_stands(l, events, e.first),
        are_lefts(l, events, Some(of), e),
        starts_first(l, e.first, k),
        all_lefts_told(l, events, Some(of), e, w, s, any, any_last),
        all_lefts_told(l, events, Some(of), e, w, s, own, theirs),
        all_started(l, e, k, any, any_last),
        forall|g: int| 0 <= g < e.lasts.len() ==> link_read(#[trigger] e.lasts[g]),
        forall|g: int|
            0 <= g < e.lasts.len() ==> starts_told(
                l,
                Some(of),
                #[trigger] chain_of(e, g),
                rows_with(e.first.len() as int, own, theirs, g),
                Value::Time(start),
            ),
        zeros_told(w, e, zero),
        forall|g: int|
            0 <= g < e.lasts.len() ==> gives_inside(
                w,
                (#[trigger] e.lasts[g]).plan,
                s,
                |u: Tuple, b: Bound| any_last(g, u, b),
                |u: Tuple| is_within(l, e, start)(g, u),
                given(e.lasts[g].var),
                |u: Tuple, b: Bound| theirs(g, u, b),
            ),
    ensures
        lefts_inside(
            w,
            e.lasts,
            e.ones,
            zero,
            s,
            joint(e.vars, any, e.vars.len() as int),
            joint(e.vars, own, e.vars.len() as int),
            any_last,
            theirs,
            |t: Tuple| starts_at(input_at(l, e.first, k), start, t),
            is_within(l, e, start),
            given,
            may_stand(l, events, Some(of), e, w),
        ),
{
    let n = e.vars.len() as int;
    let (any_first, is_first) = (joint(e.vars, any, n), joint(e.vars, own, n));
    let vars = vars_of(e.lasts);
    let with = may_stand(l, events, Some(of), e, w);
    let inside = is_within(l, e, start);
    let begins = |t: Tuple| starts_at(input_at(l, e.first, k), start, t);
    assert forall|g: int| 0 <= g < e.lasts.len() implies gives_inside(
        w,
        (#[trigger] e.lasts[g]).plan,
        s,
        |u: Tuple, b: Bound| any_last(g, u, b),
        |u: Tuple| inside(g, u),
        given(e.lasts[g].var),
        |u: Tuple, b: Bound| theirs(g, u, b),
    ) && left_inside(
        w,
        e.lasts[g],
        s,
        left_joint(any_first, vars, e.ones, zero, any_last, g),
        |u: Tuple, b: Bound| any_last(g, u, b),
        left_joint(is_first, vars, e.ones, zero, theirs, g),
        |u: Tuple, b: Bound| theirs(g, u, b),
        begins,
        |u: Tuple| inside(g, u),
        |p: Picks| with(g, p),
    ) && zeros_worth(w, e.ones[g], |m: int| zero(g, m)) && stays_inside(
        left_row(
            left_joint(any_first, vars, e.ones, zero, any_last, g),
            |u: Tuple, b: Bound| any_last(g, u, b),
            e.lasts[g].var,
        ),
        e.ones[g],
        |m: int| zero(g, m),
        begins,
    ) by {
        lemma_left_inside(l, events, of, e, w, s, any, any_last, own, theirs, zero, k, start, g);
        assert(zeros_worth(w, e.ones[g], |m: int| zero(g, m)));
    }
}

/// The same of one of them.
#[verifier::spinoff_prover]
proof fn lemma_left_inside(
    l: Lowering,
    events: Events,
    of: Window,
    e: Lefts,
    w: World,
    s: Scope,
    any: spec_fn(int, Tuple, Bound) -> bool,
    any_last: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    zero: spec_fn(int, int) -> Value,
    k: int,
    start: int,
    g: int,
)
    requires
        0 <= g < e.lasts.len(),
        in_blocks(of),
        first_stands(l, events, e.first),
        are_lefts(l, events, Some(of), e),
        starts_first(l, e.first, k),
        all_lefts_told(l, events, Some(of), e, w, s, any, any_last),
        all_lefts_told(l, events, Some(of), e, w, s, own, theirs),
        all_started(l, e, k, any, any_last),
        link_read(e.lasts[g]),
        starts_told(
            l,
            Some(of),
            chain_of(e, g),
            rows_with(e.first.len() as int, own, theirs, g),
            Value::Time(start),
        ),
    ensures
        left_inside(
            w,
            e.lasts[g],
            s,
            left_joint(
                joint(e.vars, any, e.vars.len() as int),
                vars_of(e.lasts),
                e.ones,
                zero,
                any_last,
                g,
            ),
            |u: Tuple, b: Bound| any_last(g, u, b),
            left_joint(
                joint(e.vars, own, e.vars.len() as int),
                vars_of(e.lasts),
                e.ones,
                zero,
                theirs,
                g,
            ),
            |u: Tuple, b: Bound| theirs(g, u, b),
            |t: Tuple| starts_at(input_at(l, e.first, k), start, t),
            |u: Tuple| is_within(l, e, start)(g, u),
            |p: Picks| may_stand(l, events, Some(of), e, w)(g, p),
        ),
        stays_inside(
            left_row(
                left_joint(
                    joint(e.vars, any, e.vars.len() as int),
                    vars_of(e.lasts),
                    e.ones,
                    zero,
                    any_last,
                    g,
                ),
                |u: Tuple, b: Bound| any_last(g, u, b),
                e.lasts[g].var,
            ),
            e.ones[g],
            |m: int| zero(g, m),
            |t: Tuple| starts_at(input_at(l, e.first, k), start, t),
        ),
{
    let n = e.vars.len() as int;
    let (any_first, is_first) = (joint(e.vars, any, n), joint(e.vars, own, n));
    let begins = |t: Tuple| starts_at(input_at(l, e.first, k), start, t);
    let inside = is_within(l, e, start);
    let left = left_joint(any_first, vars_of(e.lasts), e.ones, zero, any_last, g);
    let fill = |m: int| zero(g, m);
    lemma_one_left(l, events, Some(of), e, w, s, any, any_last, zero, any_first, g);
    lemma_one_left(l, events, Some(of), e, w, s, own, theirs, zero, is_first, g);
    lemma_told_apart(l, events, Some(of), e, w, s, any, any_last);
    assert(l.optional@.contains(e.given[g].0));
    assert forall|m: int| 0 <= m <= g implies (#[trigger] e.given[m]).0 < l.inputs@.len() by {
        assert(l.optional@.contains(e.given[m].0));
        assert(chain_of(e, m)[n] == e.given[m]);
    }
    assert forall|i: int| 0 <= i < e.first.len() implies (#[trigger] e.first[i]).0
        < l.inputs@.len() by {
        assert(chain_of(e, g)[i] == e.first[i]);
    }
    assert(e.ones[g] == l.inputs@[e.given[g].0 as int]);
    lemma_link_moves(l, events, Some(of), e, g);
    assert forall|t: Tuple, q: Picks, u: Tuple, b: Bound| #[trigger]
        left(t, q) && #[trigger] any_last(g, u, b) implies begins(as_one(t, u, Clash::Left))
        == begins(t) && (begins(t) && pass(w, e.lasts[g].keys, e.lasts[g].tests, s, t.row, u.row)
        ==> inside(g, u)) by {
        lemma_start_stays(l, e, any, any_last, fill, k, g, t);
        if begins(t) && pass(w, e.lasts[g].keys, e.lasts[g].tests, s, t.row, u.row) && events_at(
            l,
            e.given[g].0 as int,
        ) {
            lemma_left_window(l, events, of, e, w, s, any, any_last, k, g, start, t, u, b);
        }
    }
    assert forall|low: Tuple, r: Tuple| #[trigger]
        is_filled(e.ones[g], fill, low, r) implies begins(r) == begins(low) by {
        lemma_start_stays(l, e, any, any_last, fill, k, g, low);
    }
}

/// An input with the windows of `match` gives its variable's events of each of them.
pub(super) proof fn lemma_last_gives(
    ctx: MeansCtx,
    asked: Matched,
    sp: Span,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    seconds: int,
    lie: Lie,
    w: World,
    s: Scope,
    i: int,
)
    requires
        0 <= i < links.len(),
        feds.len() == links.len(),
        vars_of(links).no_duplicates(),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        feeds_paned(feds[i], panes[i], seconds, links[i].plan),
        fed_right(ctx, any_row(), links[i].var, feds[i]),
        clocked(ctx, links[i].var, feds[i], panes[i]),
        feds[i].reads.world == w,
        feds[i].reads.at == s,
        w.env == ctx.base.env,
        panes[i] is Some ==> panes[i] == Some(lie),
        lies(ctx.base.env, asked, lie),
        asked.seconds == Some(seconds as i64),
        0 < seconds <= i64::MAX,
        nanos(seconds) <= i64::MAX,
        spans_of(ctx, asked).contains(sp),
    ensures
        gives_inside(
            w,
            links[i].plan,
            s,
            |u: Tuple, b: Bound| all_panes(feds, panes)(i, u, b),
            |u: Tuple| in_pane(feds[i], panes[i], sp.start, u),
            sifted_of(options_of(ctx, keeps(ctx, Some(sp))), held_by(vars_of(links), feds))(
                links[i].var,
            ),
            |u: Tuple, b: Bound| one_pane(feds, panes, sp.start)(i, u, b),
        ),
{
    let any = |u: Tuple, b: Bound| all_panes(feds, panes)(i, u, b);
    assert forall|p: means::Plan, at: Scope| #[trigger]
        says_plan(links[i].plan, p) && #[trigger] within(at, s) implies (table(w, p, at) matches Ok(
        rows,
    ) ==> each_is(rows, |t: Tuple| exists|b: Bound| #[trigger] any(t, b)) && matched(
        rows.filter(|u: Tuple| in_pane(feds[i], panes[i], sp.start, u)),
        sifted_of(options_of(ctx, keeps(ctx, Some(sp))), held_by(vars_of(links), feds))(
            links[i].var,
        ),
        |u: Tuple, b: Bound| one_pane(feds, panes, sp.start)(i, u, b),
    )) by {
        lemma_input_inside(ctx, asked, sp, links, feds, panes, seconds, lie, w, s, i, p, at);
        assert((|u: Tuple| exists|b: Bound| #[trigger] all_panes(feds, panes)(i, u, b)) =~= (|
            t: Tuple,
        |
            exists|b: Bound| #[trigger] any(t, b))) by {
            let (f, g) = (
                |u: Tuple| exists|b: Bound| #[trigger] all_panes(feds, panes)(i, u, b),
                |t: Tuple| exists|b: Bound| #[trigger] any(t, b),
            );
            assert forall|t: Tuple| #[trigger] f(t) == g(t) by {
                if f(t) {
                    let b = choose|b: Bound| #[trigger] all_panes(feds, panes)(i, t, b);
                    assert(any(t, b));
                }
                if g(t) {
                    let b = choose|b: Bound| #[trigger] any(t, b);
                    assert(all_panes(feds, panes)(i, t, b));
                }
            }
            assert(f =~= g);
        }
    }
}

/// The definition reads the keys and tests of the left joins of a plan that it reads, and the
/// plan that they are over.
pub(super) proof fn lemma_lefts_read(
    j: formal::Json,
    p: means::Plan,
    m: formal::Json,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    n: int,
) -> (q: means::Plan)
    requires
        0 <= n <= lasts.len(),
        left_spine(j, m, lasts, ones, n),
        says_plan(j, p),
    ensures
        says_plan(m, q),
        forall|g: int| 0 <= g < n ==> link_read(#[trigger] lasts[g]),
    decreases n,
{
    if n <= 0 {
        p
    } else {
        let last = lasts[n - 1];
        let (k, below) = choose|k: formal::Json, below: formal::Json|
            #![trigger joins(k, JoinKind::Left, below, last.plan, last.keys, last.tests)]
            zeros_set(j, k, ones[n - 1]) && joins(
                k,
                JoinKind::Left,
                below,
                last.plan,
                last.keys,
                last.tests,
            ) && left_spine(below, m, lasts, ones, n - 1);
        let set = choose|set: Seq<(String, Term)>| #[trigger]
            are_zeroed(ones[n - 1], set, ones[n - 1].zeros@.len() as int) && if set.len() == 0 {
                j == k
            } else {
                is_step(j, "map"@, set_members(k, set))
            };
        let low = if set.len() == 0 {
            p
        } else {
            lemma_set_read(j, k, set, p);
            *p->Map_input
        };
        lemma_link_read(k, low, JoinKind::Left, below, last);
        lemma_lefts_read(below, *low->Join_left, m, lasts, ones, n - 1)
    }
}

} // verus!
