//! What `match` lists of the joined rows of a window: each placeholder has its value.
//!
//! The pages drop a row with no value of a thing of `match`, and the `group` too. What is proved
//! ([`lemma_valued`]): where `match` lists placeholders alone, which lines of `events` assign
//! (`started::starts_plainly`), no joined row of an ordinary rule lacks one, because the events
//! give each field that is assigned a value (`stood::all_given`). Of a field or a call that
//! `match` lists itself that stays a premise (`row_keys::reads_match`).
//!
//! Only code that Verus alone reads: a normal build has none of it.
use opentide_semantics::keys::lacks;
use opentide_semantics::value::{Text, Value, one};
use opentide_yaral::reading::{Kind, Query};
use vstd::prelude::*;

use super::absent_all::lemma_none_lacks;
use super::chosen::{all_picks, lemma_picks_permuted};
use super::grouped::bounds;
use super::meaning::held;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx as Pages, Member, Picks, asked_of, extends, joined, meeting, picks_of,
};
use super::meaning::stages::groups::{Span, match_value, match_values};
use super::meaning::stages::reads::{match_by, variables};
use super::meaning::value;
use super::members::{lemma_meeting, lemma_variables_once, member_of, options_of, stands};
use super::row_keys::key_values;
use super::started::starts_plainly;
use super::stood::{all_given, assigns, lemma_held_there, plain_lines};
use crate::told::windowed::ones;

verus! {

/// Whether `match` lists placeholders alone, as `match $ip over 5m`.
pub(super) open spec fn lists_names(query: Query) -> bool {
    forall|k: int| 0 <= k < match_by(query).len() ==> (#[trigger] match_by(query)[k]).is is Variable
}

/// Whether some joined events have a value of each thing of `match`.
pub(super) open spec fn is_valued(ctx: Pages, span: Option<Span>, m: Member) -> bool {
    &&& match_values(ctx, m) is Some
    &&& !lacks(ones(key_values(ctx, span, m)))
}

/// A member of a section is of a way to give each variable one of its rows, whichever order the
/// variables have.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_from(
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    vars: Seq<Text>,
    m: Member,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars.no_duplicates(),
        vars.to_set() == variables(ctx.query).to_set(),
        joined(ctx, keep).contains(m),
    ensures
        stands(ctx, member_of(ctx, m.picks)),
        m == member_of(ctx, m.picks),
        all_picks(vars, options_of(ctx, keep)).contains(m.picks),
{
    let of = options_of(ctx, keep);
    let names = variables(ctx.query);
    let all = all_picks(names, of);
    lemma_none_lacks(names, of, may_lack(ctx.query));
    let met = meeting(ctx, all);
    let last = |m: Member| !exists|i: int| 0 <= i < met.len() && extends(#[trigger] met[i], m);
    assert(joined(ctx, keep) == met.filter(last));
    met.lemma_filter_contains_rev(last, m);
    lemma_meeting(ctx, all);
    let good = |p: Picks| stands(ctx, member_of(ctx, p));
    let left = all.filter(good);
    let i = choose|i: int| 0 <= i < met.len() && met[i] == m;
    assert(m == member_of(ctx, left[i]));
    assert(left.contains(left[i]));
    all.lemma_filter_contains_rev(good, left[i]);
    all.lemma_filter_pred(good, i);
    lemma_variables_once(ctx);
    lemma_picks_permuted(names, vars, of);
    let others = all_picks(vars, of);
    assert(all.to_multiset().count(m.picks) > 0) by {
        all.to_multiset_ensures();
    }
    others.to_multiset_ensures();
}

/// What a placeholder is as a key.
proof fn lemma_name_value(ctx: Pages, m: Member, k: int)
    requires
        plain_lines(ctx.query),
        all_given(ctx, m.picks),
        m == member_of(ctx, m.picks),
        starts_plainly(ctx.query),
        0 <= k < match_by(ctx.query).len(),
        match_by(ctx.query)[k].is is Variable,
    ensures
        match_value(ctx, m, match_by(ctx.query)[k]) is Some,
        !(one(value(asked_of(ctx, m), match_by(ctx.query)[k], 0)) is Missing),
{
    let part = match_by(ctx.query)[k];
    if let Kind::Variable(x) = part.is {
        assert(assigns(ctx.query, x@));
        lemma_held_there(ctx, m.picks, x@);
        assert(value(asked_of(ctx, m), part, 0) == held(asked_of(ctx, m), x@));
    }
}

/// So joined events have a value of each thing of a `match` that lists placeholders.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_valued(ctx: Pages, span: Option<Span>, m: Member)
    requires
        plain_lines(ctx.query),
        all_given(ctx, m.picks),
        m == member_of(ctx, m.picks),
        starts_plainly(ctx.query),
        lists_names(ctx.query),
    ensures
        is_valued(ctx, span, m),
{
    hide(all_given);
    hide(starts_plainly);
    hide(plain_lines);
    hide(member_of);
    hide(value);
    let by = match_by(ctx.query);
    let values = key_values(ctx, span, m);
    assert forall|k: int| 0 <= k < by.len() implies match_value(ctx, m, #[trigger] by[k]) is Some
        && !(one(value(asked_of(ctx, m), by[k], 0)) is Missing) by {
        lemma_name_value(ctx, m, k);
    }
    assert forall|i: int| 0 <= i < values.len() implies !((#[trigger] ones(
        values,
    )[i]) is Missing) by {
        if i < by.len() {
            assert(values[i] == value(asked_of(ctx, m), by[i], 0));
        } else {
            assert(values[i] == bounds(span)[i - by.len()]);
        }
    }
}

} // verus!
