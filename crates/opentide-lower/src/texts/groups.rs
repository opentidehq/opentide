//! What the groups of a regular expression hold: each match that is found has the whole of it
//! and each group of the pattern.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    Found, Tree, Want, first_in, fresh, from_here, matches_from, outcomes, outcomes_in,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, read_pattern, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

verus! {

/// Whether each match has as many groups.
pub open spec fn have_groups(found: Seq<Found>, groups: nat) -> bool {
    forall|i: int| 0 <= i < found.len() ==> (#[trigger] found[i]).end.groups.len() == groups
}

/// Each match of a pattern has its groups.
#[verifier::spinoff_prover]
proof fn lemma_grouped(dialect: Dialect, t: Tree, s: Text, groups: nat, at: nat, last: Option<nat>)
    ensures
        have_groups(matches_from(dialect, t, s, groups, at, last), groups),
    decreases s.len() + 1 - at,
{
    if at <= s.len() {
        let of = outcomes(t, s, fresh(at, groups));
        outcomes_in(t, s, fresh(at, groups), groups);
        first_in(of, Want::Any, s, at, groups);
        first_in(of, Want::Past(at), s, at, groups);
        let any = from_here(t, s, groups, at, Want::Any);
        let past = from_here(t, s, groups, at, Want::Past(at));
        assert(any matches Some(x) ==> x.groups.len() == groups);
        assert(past matches Some(y) ==> y.groups.len() == groups);
        if let Some(x) = any {
            if at < x.at && x.at <= s.len() {
                lemma_grouped(dialect, t, s, groups, x.at, Some(x.at));
            }
        }
        if let Some(y) = past {
            if at < y.at && y.at <= s.len() {
                lemma_grouped(dialect, t, s, groups, y.at, Some(y.at));
            }
        }
        lemma_grouped(dialect, t, s, groups, at + 1, Some(at));
        lemma_grouped(dialect, t, s, groups, at + 1, last);
    }
}

/// The matches that are found have the whole match and each group of the pattern.
#[verifier::spinoff_prover]
pub proof fn lemma_match_groups(dialect: Dialect, pattern: Text, case: Case, asks: Asks, s: Text)
    requires
        !(asks is Whole),
    ensures
        read_pattern(dialect, pattern, Seq::empty(), case, asks) matches Some(of) ==> (
        regex_matches(dialect, pattern, Seq::empty(), case, asks, s) matches Some(found) && forall|
            i: int,
        |
            0 <= i < found.len() ==> (#[trigger] found[i]).groups.len() == of.groups + 1
                && found[i].groups[0] is Some),
{
    reveal(regex_matches);
    if let Some(of) = read_pattern(dialect, pattern, Seq::empty(), case, asks) {
        lemma_grouped(dialect, of.tree, s, of.groups, 0, None);
    }
}

/// In an empty text there is one match or none, and it is empty.
#[verifier::spinoff_prover]
pub proof fn lemma_match_of_nothing(
    dialect: Dialect,
    pattern: Text,
    case: Case,
    asks: Asks,
    s: Text,
)
    requires
        !(asks is Whole),
        s.len() == 0,
    ensures
        regex_matches(dialect, pattern, Seq::empty(), case, asks, s) matches Some(found)
            ==> found.len() <= 1 && (found.len() == 1 ==> found[0].start == 0),
{
    reveal(regex_matches);
    if let Some(of) = read_pattern(dialect, pattern, Seq::empty(), case, asks) {
        reveal_with_fuel(matches_from, 2);
    }
}

} // verus!
