//! The successive matches of a regular expression in a text (specs/mir.md,
//! "Regular expressions", "How a text is matched").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    State, Tree, Want, all_matches, first_in, first_of, fresh, from_here, is_in, matches_from,
    outcomes, outcomes_in,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::match_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::Dialect;

use crate::budget::{Budget, MOST_NESTED};
use crate::given::Ended;
use crate::leads::{Memory, Stand, Todo, Wants, search_with};
#[cfg(verus_keep_ghost)]
use crate::leads::{does, is_short, state_if, state_of, want_of};
use crate::pattern::Pattern;
#[cfg(verus_keep_ghost)]
use crate::pattern::is_read;
#[cfg(verus_keep_ghost)]
use crate::tree::{number_of, tree_of};

/// A match: where it starts, and the state it ends in.
#[verus_verify]
pub(crate) struct Found {
    /// Where it starts.
    pub start: usize,
    /// Its end, and what its groups hold.
    pub end: Stand,
}

verus! {

/// A match as the definition has it.
pub(crate) open(crate) spec fn found_of(of: Found) -> opentide_semantics::pattern::Found {
    opentide_semantics::pattern::Found { start: of.start as nat, end: state_of(of.end) }
}

/// The same of some.
pub(crate) open(crate) spec fn founds(of: Seq<Found>) -> Seq<opentide_semantics::pattern::Found> {
    of.map_values(|x: Found| found_of(x))
}

/// Matches with the text of their groups.
pub(crate) open(crate) spec fn matched(of: Seq<Found>, s: Text, names: Seq<(Text, nat)>) -> Seq<
    opentide_semantics::text::Match,
> {
    founds(of).map_values(|x: opentide_semantics::pattern::Found| match_of(s, x, names))
}

/// The matches of a pattern in a text.
pub(crate) open(crate) spec fn all_of(dialect: Dialect, of: Pattern, s: Text, whole: bool) -> Seq<
    opentide_semantics::pattern::Found,
> {
    all_matches(dialect, tree_of(of.nodes@, of.root as nat), s, of.groups as nat, whole)
}

/// Whether it, and what its groups hold, stands in the text.
pub(crate) open(crate) spec fn stands_in(x: Found, s: Text, groups: usize) -> bool {
    &&& x.start <= x.end.at <= s.len()
    &&& x.end.groups@.len() == groups
    &&& forall|i: int|
        0 <= i < x.end.groups@.len() ==> (#[trigger] x.end.groups@[i] matches Some((a, b)) ==> a
            <= b <= s.len())
}

/// Whether matches stand in the text, one behind the other.
pub(crate) open(crate) spec fn in_line(of: Seq<Found>, s: Text, groups: usize) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> stands_in(#[trigger] of[i], s, groups)
    &&& forall|i: int, j: int|
        0 <= i < j < of.len() ==> (#[trigger] of[i]).end.at <= (#[trigger] of[j]).start
}

/// What holds of a state holds of what it is here.
proof fn lemma_in(x: Stand, s: Text, from: usize, groups: usize)
    requires
        is_in(state_of(x), s, from as nat, groups as nat),
    ensures
        stands_in(Found { start: from, end: x }, s, groups),
{
    let g = state_of(x).groups;
    assert(g.len() == x.groups@.len());
    assert forall|i: int| 0 <= i < x.groups@.len() implies (#[trigger] x.groups@[i] matches Some(
        (a, b),
    ) ==> a <= b <= s.len()) by {
        assert(g[i] is Some == x.groups@[i] is Some);
    }
}

} // verus!

/// The first wanted outcome from a place.
#[verus_spec(r =>
    requires
        is_read(*of),
        at <= s@.len(),
        old(memory).is_right(of.nodes@, s@, want_of(want)),
    ensures
        final(memory).is_right(of.nodes@, s@, want_of(want)),
        match r {
            Ok(r) => state_if(r) == from_here(
                tree_of(of.nodes@, of.root as nat),
                s@,
                of.groups as nat,
                at as nat,
                want_of(want),
            ) && (r matches Some(x) ==> stands_in(Found { start: at, end: x }, s@, of.groups)),
            Err(why) => is_short(why),
        },
)]
fn from_place(
    of: &Pattern,
    s: &[char],
    at: usize,
    want: Wants,
    budget: &Budget,
    memory: &mut Memory,
) -> Result<Option<Stand>, Ended> {
    budget.spend(of.groups as u64)?;
    let mut groups: Vec<Option<(usize, usize)>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            groups@.len() <= of.groups,
            forall|k: int| 0 <= k < groups@.len() ==> #[trigger] groups@[k] is None,
        decreases of.groups - groups@.len(),
    ))]
    while groups.len() < of.groups {
        groups.push(None);
    }
    let start = Stand { at, groups };
    proof! {
        assert(state_of(start).groups =~= fresh(at as nat, of.groups as nat).groups);
        crate::leads::lemma_node(of.nodes@, s@, of.root, state_of(start));
    }
    let found = search_with(
        &of.nodes,
        s,
        Todo::Node(of.root),
        start,
        want,
        of.root,
        MOST_NESTED,
        budget,
        memory,
    )?;
    proof! {
        let t = tree_of(of.nodes@, of.root as nat);
        let from = fresh(at as nat, of.groups as nat);
        outcomes_in(t, s@, from, of.groups as nat);
        first_in(outcomes(t, s@, from), want_of(want), s@, at as nat, of.groups as nat);
        if found is Some {
            lemma_in(found->0, s@, at, of.groups);
        }
    }
    Ok(found)
}

/// The first match.
#[verus_spec(r =>
    requires
        is_read(*of),
    ensures
        match r {
            Ok(Some(x)) => all_of(dialect, *of, s@, whole).len() > 0 && all_of(dialect, *of, s@, whole)[0]
                == found_of(x) && stands_in(x, s@, of.groups),
            Ok(None) => all_of(dialect, *of, s@, whole).len() == 0,
            Err(why) => is_short(why),
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
pub(crate) fn first(
    dialect: Dialect,
    of: &Pattern,
    s: &[char],
    whole: bool,
    budget: &Budget,
) -> Result<Option<Found>, Ended> {
    // What leads nowhere from one place is known from the others.
    let mut memory = Memory::new(&of.nodes, s.len());
    if whole {
        return Ok(
            match from_place(of, s, 0, Wants::EndsAt(s.len()), budget, &mut memory)? {
                Some(end) => Some(Found { start: 0, end }),
                None => None,
            },
        );
    }
    let mut at: usize = 0;
    proof_decl! { let ghost t = tree_of(of.nodes@, of.root as nat); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_read(*of),
            !whole,
            memory.is_right(of.nodes@, s@, opentide_semantics::pattern::Want::Any),
            t == tree_of(of.nodes@, of.root as nat),
            at <= s@.len() + 1,
            all_of(dialect, *of, s@, whole) == matches_from(dialect, t, s@, of.groups as nat, at as nat, None),
        decreases s@.len() + 1 - at,
    ))]
    loop {
        if at > s.len() {
            return Ok(None);
        }
        if let Some(end) = from_place(of, s, at, Wants::Any, budget, &mut memory)? {
            return Ok(Some(Found { start: at, end }));
        }
        if at == s.len() {
            proof! {
                assert(matches_from(dialect, t, s@, of.groups as nat, (at + 1) as nat, None).len() == 0);
            }
            return Ok(None);
        }
        at += 1;
    }
}

/// The matches, one behind the other.
#[verus_spec(r =>
    requires
        is_read(*of),
    ensures
        match r {
            Ok(r) => founds(r@) == all_of(dialect, *of, s@, whole) && in_line(r@, s@, of.groups),
            Err(why) => is_short(why),
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
pub(crate) fn every(
    dialect: Dialect,
    of: &Pattern,
    s: &[char],
    whole: bool,
    budget: &Budget,
) -> Result<Vec<Found>, Ended> {
    let mut out: Vec<Found> = Vec::new();
    // What leads nowhere from one place is known from the others.
    let mut memory = Memory::new(&of.nodes, s.len());
    if whole {
        if let Some(end) = from_place(of, s, 0, Wants::EndsAt(s.len()), budget, &mut memory)? {
            out.push(Found { start: 0, end });
        }
        proof! { assert(founds(out@) =~= all_of(dialect, *of, s@, whole)); }
        return Ok(out);
    }
    let size = 64u64.saturating_add((of.groups as u64).saturating_mul(24));
    let mut at: usize = 0;
    let mut last: Option<usize> = None;
    proof_decl! { let ghost t = tree_of(of.nodes@, of.root as nat); }
    proof! {
        assert(founds(out@) =~= Seq::empty());
        assert(Seq::empty() + matches_from(dialect, t, s@, of.groups as nat, 0, None) =~= matches_from(
            dialect,
            t,
            s@,
            of.groups as nat,
            0,
            None,
        ));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_read(*of),
            !whole,
            memory.is_right(of.nodes@, s@, opentide_semantics::pattern::Want::Any),
            t == tree_of(of.nodes@, of.root as nat),
            at <= s@.len(),
            in_line(out@, s@, of.groups),
            forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i]).end.at <= at,
            all_of(dialect, *of, s@, whole) == founds(out@) + matches_from(
                dialect,
                t,
                s@,
                of.groups as nat,
                at as nat,
                number_of(last),
            ),
        decreases s@.len() - at,
    ))]
    loop {
        proof_decl! { let ghost was = out@; }
        let mut next = Turn {
            at,
            by: false,
            last,
        };
        if let Some(end) = from_place(of, s, at, Wants::Any, budget, &mut memory)? {
            if at < end.at {
                next = Turn {
                    at: end.at,
                    by: true,
                    last: Some(end.at),
                };
                budget.hold(size)?;
                out.push(Found { start: at, end });
                proof! { assert(founds(out@) =~= founds(was).push(found_of(out@.last()))); }
            } else if !(matches!(dialect, Dialect::Re2 | Dialect::Kusto | Dialect::Rust)
                && is_at(last, at))
            {
                next = Turn {
                    at,
                    by: false,
                    last: Some(at),
                };
                budget.hold(size)?;
                out.push(Found { start: at, end });
                proof! { assert(founds(out@) =~= founds(was).push(found_of(out@.last()))); }
                if matches!(dialect, Dialect::Pcre) {
                    proof_decl! { let ghost between = out@; }
                    if let Some(end) = from_place(
                        of,
                        s,
                        at,
                        Wants::Past(at),
                        budget,
                        &mut Memory::new(&of.nodes, s.len()),
                    )? {
                        if at < end.at {
                            next = Turn {
                                at: end.at,
                                by: true,
                                last: Some(end.at),
                            };
                            budget.hold(size)?;
                            out.push(Found { start: at, end });
                            proof! {
                                assert(founds(out@) =~= founds(between).push(found_of(out@.last())));
                            }
                        }
                    }
                }
            }
        }
        proof_decl! {
            let ghost then = if next.by { next.at as nat } else { (at + 1) as nat };
            let ghost rest = matches_from(dialect, t, s@, of.groups as nat, then, number_of(next.last));
        }
        proof! {
            assert(founds(was) + matches_from(
                dialect,
                t,
                s@,
                of.groups as nat,
                at as nat,
                number_of(last),
            ) =~= founds(out@) + rest);
        }
        last = next.last;
        if next.by {
            at = next.at;
        } else {
            if at == s.len() {
                proof! {
                    assert(rest =~= Seq::empty());
                    assert(founds(out@) + rest =~= founds(out@));
                }
                return Ok(out);
            }
            at += 1;
        }
    }
}

/// Where the next match is looked for.
#[verus_verify]
struct Turn {
    /// The place.
    at: usize,
    /// Whether it is behind a match, and not one further.
    by: bool,
    /// Where the last match ended.
    last: Option<usize>,
}

/// Whether a place that may not be is this one.
#[verus_spec(r =>
    ensures
        r == (number_of(of) == Some(at as nat)),
)]
fn is_at(of: Option<usize>, at: usize) -> bool {
    match of {
        Some(of) => of == at,
        None => false,
    }
}
