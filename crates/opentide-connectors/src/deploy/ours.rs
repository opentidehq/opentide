//! Verus: proved in #5377
//!
//! Which rules of a tenant are the one being deployed, for every connector:
//! the words its licence is written in.
//!
//! A rule is ours ([`Ask`]) when the tenant's whole listing shows it with our
//! marker and no other rule binds its id. So a listing can show that none is
//! ours, which is what a create rests on, or that exactly one is, which is what
//! a write to a rule deployment state does not record rests on.
//!
//! Proved with Verus: [`ours`] reads a listing of the tenant asked about and no
//! other, never one that still holds the recorded id answered not found; and
//! `lemma_right`, that each step the deploy takes ([`Step`](super::steps::Step))
//! on such a listing is one a licence may allow (`rightful`). What a marker is
//! on the platform is the connector's to say. A normal build erases the specs
//! and proofs.

use std::sync::Arc;

use opentide_compile::marker::is_uuid;
#[cfg(verus_keep_ghost)]
use opentide_core::ids::shaped;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
use opentide_workspace::state::delete::Clearance;
#[cfg(verus_keep_ghost)]
use opentide_workspace::state::delete::{Identity, may_delete};
use vstd::prelude::*;

use super::adopt::Listing;
#[cfg(verus_keep_ghost)]
use super::adopt::{Target, candidate, texts};
use super::listed::{Held, Place};
#[cfg(verus_keep_ghost)]
use super::listed::{Seen, lists, marks_one};
use super::steps::Rule;
#[cfg(verus_keep_ghost)]
use super::steps::{Ask, Grounds, grounded, only_ours};
#[cfg(verus_keep_ghost)]
use crate::connector::Operation;

/// A staging copy to clean up: the fields of a
/// [`StagedDelete`](crate::connector::StagedDelete), each as it is.
#[verus_verify]
#[derive(Debug)]
pub(crate) struct Staged<'r> {
    /// Its id on the tenant.
    pub(crate) id: &'r str,
    /// The rule it was deployed for.
    pub(crate) uuid: &'r str,
    /// Whether it must carry the rule's marker.
    pub(crate) marked: bool,
    /// What its delete is decided on.
    pub(crate) clearance: Clearance,
}

/// The uuid a lookup of *rule* looks for in the markers, and whether it can:
/// an adoption is decided by its marker alone, so only a UUID will do. A
/// recorded rule's marker that is not a UUID names no rule, but the listing
/// still says whether the recorded id is gone.
#[verus_spec(r =>
    ensures
        r matches Some(uuid) ==> uuid@ == uuid_of(*rule.ask) && (rule.ask.adopt ==> shaped(
            uuid@,
            false,
        )),
)]
pub(crate) fn looked_for<'r>(rule: &Rule<'r>) -> Option<&'r str> {
    if rule.ask.adopt {
        if is_uuid(rule.ask.rule_id) {
            Some(rule.ask.rule_id)
        } else {
            None
        }
    } else {
        rule.ask.uuid
    }
}

/// What the tenant's listing *held* says of a rule: the ids of those that
/// carry its *marker*, and that listing. A listing that still holds the
/// recorded id *gone*, marked or not, contradicts the answer that it is gone.
/// `None` for a listing of another place than *at*.
#[verus_spec(r =>
    ensures
        r matches Some((found, held)) ==> (found matches Listing::Complete(ids) ==> held matches Some(
            held,
        ) && {
            let seen = (*held).seen();
            &&& seen.sound()
            &&& seen.at == at.at()
            &&& tied(seen, marker@, ids@)
            &&& gone matches Some(id) ==> !lists(seen.rules(), id@)
        }),
)]
pub(crate) fn ours<P: Place>(
    held: Option<Arc<Held<P>>>,
    at: &P,
    marker: &str,
    gone: Option<&str>,
) -> Option<(Listing, Option<Arc<Held<P>>>)> {
    let Some(held) = held else {
        return Some((Listing::StillListed, None));
    };
    if !held.is_of(at) {
        return None;
    }
    let still = match gone {
        Some(id) => held.lists(id),
        None => false,
    };
    if still {
        return Some((Listing::StillListed, None));
    }
    let ids = held.marked(marker);
    proof! { held.lemma_sound(); }
    Some((Listing::Complete(ids), Some(held)))
}

// The contract: whose rule a rule is. Ghost only, erased from a normal build.
verus! {

/// The UUID that names the rule of `ask`: an adoption names the rule by it;
/// any other request by its recorded id, its UUID being its own.
pub(crate) open(crate) spec fn uuid_of(ask: Ask<'_>) -> Seq<char> {
    if ask.adopt {
        ask.rule_id@
    } else {
        match ask.uuid {
            Some(uuid) => uuid@,
            None => Seq::empty(),
        }
    }
}

/// The rule `id` of `seen` is one of `ask`'s: it carries its `marker`, and no
/// other rule binds its id.
pub(crate) open(crate) spec fn is_ours<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    seen: Seen<P>,
    id: Seq<char>,
) -> bool {
    &&& id.len() > 0
    &&& !texts(ask.bound@).contains(id)
    &&& exists|held: Seq<char>| #[trigger]
        marks_one(seen.rules(), marker, held) && trimmed(held) == id
}

/// `seen` is the whole listing of the tenant at `at`, and can tell which rules
/// are `ask`'s: the ids other rules bind are known, its marker is a UUID's, and
/// the recorded id, if it has one, is not listed.
pub(crate) open(crate) spec fn tells<P: Place>(ask: Ask<'_>, at: P::At, seen: Seen<P>) -> bool {
    &&& seen.sound()
    &&& seen.at == at
    &&& ask.bound_known
    &&& if ask.adopt {
        shaped(uuid_of(ask), false)
    } else {
        !lists(seen.rules(), ask.rule_id@)
    }
}

/// `seen` shows that the tenant holds no rule of `ask`'s.
pub(crate) open(crate) spec fn none_ours<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
    seen: Seen<P>,
) -> bool {
    tells(ask, at, seen) && forall|id: Seq<char>| !#[trigger] is_ours(ask, marker, seen, id)
}

/// `seen` shows that the rule `id`, and no other, is `ask`'s.
pub(crate) open(crate) spec fn one_ours<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
    seen: Seen<P>,
    id: Seq<char>,
) -> bool {
    tells(ask, at, seen) && is_ours(ask, marker, seen, id) && forall|other: Seq<char>| #[trigger]
        is_ours(ask, marker, seen, other) ==> other == id
}

/// `id` is the one deployment state records for `ask`'s rule.
pub(crate) open(crate) spec fn recorded(ask: Ask<'_>, id: Seq<char>) -> bool {
    !ask.adopt && !(ask.operation is Create) && id == ask.rule_id@
}

/// The rule `id` is `ask`'s: the recorded one, or the only one of the listing.
pub(crate) open(crate) spec fn theirs<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
    id: Seq<char>,
) -> bool {
    recorded(ask, id) || exists|seen: Seen<P>| #[trigger] one_ours(ask, marker, at, seen, id)
}

/// `target` is what `ask` may be sent to. A create: the caller asked for it
/// with no lookup, or the tenant holds no rule of `ask`'s; and `gone`, the
/// tenant's answer that the recorded rule is not there, when `ask` updates one.
/// Any other: the rule is `ask`'s, and a delete is permitted.
pub(crate) open(crate) spec fn rightful<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
    target: Target,
    gone: bool,
) -> bool {
    match target {
        Target::Create => match ask.operation {
            Operation::Create => !ask.adopt || exists|seen: Seen<P>| #[trigger]
                none_ours(ask, marker, at, seen),
            Operation::Update => !ask.adopt && gone && exists|seen: Seen<P>| #[trigger]
                none_ours(ask, marker, at, seen),
            _ => false,
        },
        Target::Existing(id) => !(ask.operation is Delete) && theirs::<P>(ask, marker, at, id@),
        Target::Delete(permit) => ask.operation is Delete && {
            ||| recorded(ask, permit@) && may_delete(ask.clearance, permit@, Identity::Recorded)
            ||| may_delete(ask.clearance, permit@, Identity::Proven) && exists|seen: Seen<P>|
             #[trigger]
                one_ours(ask, marker, at, seen, permit@)
        },
    }
}

/// The delete that `ask` is may not be sent: its clearance does not permit it
/// for the rule that is `ask`'s.
pub(crate) open(crate) spec fn withheld<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
) -> bool {
    ask.operation is Delete && {
        ||| recorded(ask, ask.rule_id@) && !may_delete(
            ask.clearance,
            ask.rule_id@,
            Identity::Recorded,
        )
        ||| exists|seen: Seen<P>, id: Seq<char>| #[trigger]
            one_ours(ask, marker, at, seen, id) && !may_delete(ask.clearance, id, Identity::Proven)
    }
}

/// What the listing `held` was read from.
pub(crate) open(crate) spec fn seen_of<P: Place>(held: Option<Arc<Held<P>>>) -> Option<Seen<P>> {
    match held {
        Some(held) => Some((*held).seen()),
        None => None,
    }
}

/// `ids` are the rules of `seen` that carry `marker`.
pub(crate) open(crate) spec fn tied<P: Place>(
    seen: Seen<P>,
    marker: Seq<char>,
    ids: Seq<String>,
) -> bool {
    forall|id: Seq<char>| #[trigger]
        marks_one(seen.rules(), marker, id) <==> exists|k: int|
            0 <= k < ids.len() && #[trigger] ids[k]@ == id
}

/// What the grounds of a step rest on: `seen` is the listing they were looked
/// up in, and `gone` the tenant's answer that the recorded rule is not there.
pub(crate) open(crate) spec fn rests<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
    grounds: Grounds,
    seen: Option<Seen<P>>,
    gone: bool,
) -> bool {
    match grounds {
        Grounds::Asked | Grounds::Recorded => true,
        // No proved connector's answer leads here: none says that the rule of a
        // request with no marker is gone.
        Grounds::Unmarked => false,
        Grounds::Looked { stale, listed, .. } => {
            &&& stale is None ==> ask.adopt
            &&& stale matches Some(id) ==> !ask.adopt && id == ask.rule_id@ && (
            ask.operation is Update ==> gone)
            &&& seen matches Some(seen) && {
                &&& seen.sound()
                &&& seen.at == at
                &&& tied(seen, marker, listed)
                &&& ask.adopt ==> shaped(uuid_of(ask), false)
                &&& stale matches Some(id) ==> !lists(seen.rules(), id)
            }
        },
    }
}

/// The candidates of the listed ids are the rules that are `ask`'s.
proof fn lemma_candidates<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    seen: Seen<P>,
    listed: Seq<String>,
    id: Seq<char>,
)
    requires
        tied(seen, marker, listed),
    ensures
        candidate(listed, ask.bound@, id) <==> is_ours(ask, marker, seen, id),
{
    if candidate(listed, ask.bound@, id) {
        let k = choose|k: int| 0 <= k < listed.len() && trimmed(#[trigger] listed[k]@) == id;
        assert(marks_one(seen.rules(), marker, listed[k]@));
    }
    if is_ours(ask, marker, seen, id) {
        let held = choose|held: Seq<char>| #[trigger]
            marks_one(seen.rules(), marker, held) && trimmed(held) == id;
        let k = choose|k: int| 0 <= k < listed.len() && #[trigger] listed[k]@ == held;
        assert(trimmed(listed[k]@) == id);
    }
}

/// The one rule that a lookup in `seen` finds is `ask`'s.
pub(crate) proof fn lemma_found<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
    stale: Option<Seq<char>>,
    listed: Seq<String>,
    seen: Option<Seen<P>>,
    gone: bool,
)
    requires
        rests::<P>(ask, marker, at, Grounds::Looked { stale, listed, ours: None }, seen, gone),
    ensures
        forall|id: Seq<char>| #[trigger]
            only_ours(ask, stale, listed, id) ==> one_ours(ask, marker, at, seen->Some_0, id),
{
    let seen = seen->Some_0;
    assert forall|id: Seq<char>| #[trigger] only_ours(ask, stale, listed, id) implies one_ours(
        ask,
        marker,
        at,
        seen,
        id,
    ) by {
        assert forall|other: Seq<char>| #[trigger]
            is_ours(ask, marker, seen, other) <==> candidate(listed, ask.bound@, other) by {
            lemma_candidates(ask, marker, seen, listed, other);
        }
    }
}

/// A step with its grounds goes to a target that `ask` may be sent to.
pub(crate) proof fn lemma_right<P: Place>(
    ask: Ask<'_>,
    marker: Seq<char>,
    at: P::At,
    target: Target,
    grounds: Grounds,
    seen: Option<Seen<P>>,
    gone: bool,
)
    requires
        grounded(ask, target, grounds),
        rests::<P>(ask, marker, at, grounds, seen, gone),
    ensures
        rightful::<P>(ask, marker, at, target, gone),
{
    if let Grounds::Looked { stale, listed, ours } = grounds {
        let seen = seen->Some_0;
        assert forall|id: Seq<char>| #[trigger]
            candidate(listed, ask.bound@, id) <==> is_ours(ask, marker, seen, id) by {
            lemma_candidates(ask, marker, seen, listed, id);
        }
        assert forall|id: Seq<char>| #[trigger]
            is_ours(ask, marker, seen, id) <==> candidate(listed, ask.bound@, id) by {
            lemma_candidates(ask, marker, seen, listed, id);
        }
        match ours {
            None => assert(none_ours(ask, marker, at, seen)),
            Some(id) => assert(one_ours(ask, marker, at, seen, id)),
        }
    }
}

} // verus!
