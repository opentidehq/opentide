//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, Verification V2.
//!
//! Pull-request staging: what deploy does for a rule with no binding, decided from one full
//! listing of the tenant's rules.

use vstd::hash_set::StringHashSet;
use vstd::prelude::*;

use crate::marker::Marker;
#[cfg(verus_keep_ghost)]
use crate::marker::ends_with_line;

/// One rule of the listing.
#[verus_verify]
#[derive(Debug)]
pub struct Node {
    /// Wiz's id.
    pub id: String,
    /// Whether Wiz reports the rule as built in.
    pub builtin: bool,
    /// Whether `deletedAt` is set.
    pub deleted: bool,
    /// The description; empty when Wiz answers none.
    pub description: String,
}

/// What to do. Rules are named by their position in the listing.
#[verus_verify]
#[derive(Debug, PartialEq, Eq)]
pub enum Decision {
    /// No rule is a candidate: the create proceeds.
    Create,
    /// One candidate: record its id (`wiz_rule_adopted`).
    Adopt(usize),
    /// Several candidates: the rule fails, naming every id (`wiz_rule_duplicated`).
    Duplicated(Vec<usize>),
    /// The listing may be incomplete: the rule fails and is never created
    /// (`wiz_rule_lookup_failed`).
    LookupFailed,
}

/// The most pages a listing may take (spec: Pull-request staging, "at most 1000 pages").
#[verus_verify]
pub const MAX_PAGES: usize = 1000;

/// Whether the listing took at most [`MAX_PAGES`] pages, every page but the last said
/// `hasNextPage`, and the last did not.
#[verus_spec(r => ensures r == complete(has_next@))]
fn is_complete(has_next: &[bool]) -> bool {
    let n = has_next.len();
    if n == 0 || n > MAX_PAGES || has_next[n - 1] {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == has_next@.len(),
            n > 0,
            i < n,
            forall|k: int| 0 <= k < i ==> #[trigger] has_next@[k],
        decreases n - i,
    ))]
    while i < n - 1 {
        if !has_next[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether no id appears twice.
#[verus_spec(r => ensures r == distinct(nodes@))]
fn is_distinct(nodes: &[Node]) -> bool {
    let mut seen = StringHashSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= nodes@.len(),
            seen.well_formed(),
            forall|t: Seq<char>| #[trigger] seen@.contains(t) <==> exists|k: int|
                0 <= k < i && (#[trigger] nodes@[k]).id@ == t,
            distinct(nodes@.take(i as int)),
        decreases nodes@.len() - i,
    ))]
    while i < nodes.len() {
        if seen.contains(nodes[i].id.as_str()) {
            proof! {
                let k = choose|k: int| 0 <= k < i && (#[trigger] nodes@[k]).id@ == nodes@[i as int].id@;
                assert(nodes@[k].id@ == nodes@[i as int].id@);
            }
            return false;
        }
        proof_decl! { let ghost before = seen@; }
        seen.insert(nodes[i].id.clone());
        proof! {
            let id = nodes@[i as int].id@;
            assert(seen@ =~= before.insert(id));
            assert forall|t: Seq<char>| #[trigger] seen@.contains(t) <==> exists|k: int|
                0 <= k < i + 1 && (#[trigger] nodes@[k]).id@ == t by {
                if seen@.contains(t) {
                    if t == id {
                        assert(nodes@[i as int].id@ == t);
                    } else {
                        assert(before.contains(t));
                    }
                }
                if exists|k: int| 0 <= k < i + 1 && (#[trigger] nodes@[k]).id@ == t {
                    let k = choose|k: int| 0 <= k < i + 1 && (#[trigger] nodes@[k]).id@ == t;
                    if k < i {
                        assert(before.contains(t));
                    }
                }
            }
            assert(distinct(nodes@.take(i + 1))) by {
                assert forall|a: int, b: int| 0 <= a < b < i + 1 implies (#[trigger] nodes@.take(i + 1)[a]).id@
                    != (#[trigger] nodes@.take(i + 1)[b]).id@ by {
                    if b < i {
                        assert(nodes@.take(i as int)[a].id@ != nodes@.take(i as int)[b].id@);
                    } else {
                        assert(!before.contains(id));
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(nodes@.take(i as int) =~= nodes@); }
    true
}

/// The decision over a listing: `nodes` are the rules of every page, in order, and
/// `has_next` each page's `hasNextPage`. A candidate is a rule that is not built in, not
/// deleted and has the marker.
#[must_use]
#[verus_spec(r =>
    requires marker.wf(),
    ensures intended(r, nodes@, has_next@, marker@),
)]
pub fn decide(nodes: &[Node], has_next: &[bool], marker: &Marker) -> Decision {
    if !is_complete(has_next) || !is_distinct(nodes) {
        return Decision::LookupFailed;
    }
    let mut found: Vec<usize> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= nodes@.len(),
            marker.wf(),
            found@ == candidates(nodes@.take(i as int), marker@),
        decreases nodes@.len() - i,
    ))]
    while i < nodes.len() {
        proof! { assert(nodes@.take(i + 1).drop_last() =~= nodes@.take(i as int)); }
        let node = &nodes[i];
        if !node.builtin && !node.deleted && marker.has_marker(node.description.as_str()) {
            found.push(i);
        }
        i += 1;
    }
    proof! { assert(nodes@.take(i as int) =~= nodes@); }
    if found.is_empty() {
        Decision::Create
    } else if found.len() == 1 {
        Decision::Adopt(found[0])
    } else {
        Decision::Duplicated(found)
    }
}

verus! {

/// Never a built-in rule, never a deleted one, only one with the marker.
pub open spec fn candidate(n: Node, line: Seq<char>) -> bool {
    !n.builtin && !n.deleted && ends_with_line(n.description@, line)
}

/// The positions of the candidates, in order.
pub open spec fn candidates(nodes: Seq<Node>, line: Seq<char>) -> Seq<usize>
    decreases nodes.len(),
{
    if nodes.len() == 0 {
        Seq::empty()
    } else if candidate(nodes.last(), line) {
        candidates(nodes.drop_last(), line).push((nodes.len() - 1) as usize)
    } else {
        candidates(nodes.drop_last(), line)
    }
}

/// "At most `MAX_PAGES` pages, every page but the last said `hasNextPage` and the last did not."
pub open spec fn complete(has_next: Seq<bool>) -> bool {
    &&& has_next.len() > 0
    &&& has_next.len() <= MAX_PAGES
    &&& !has_next.last()
    &&& forall|i: int| 0 <= i < has_next.len() - 1 ==> #[trigger] has_next[i]
}

/// "No id appears twice."
pub open spec fn distinct(nodes: Seq<Node>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < nodes.len() ==> (#[trigger] nodes[i]).id@ != (#[trigger] nodes[j]).id@
}

/// V2's table: whether `d` is the decision for this listing.
pub open spec fn intended(
    d: Decision,
    nodes: Seq<Node>,
    has_next: Seq<bool>,
    line: Seq<char>,
) -> bool {
    let found = candidates(nodes, line);
    if !complete(has_next) || !distinct(nodes) {
        d is LookupFailed
    } else if found.len() == 0 {
        d is Create
    } else if found.len() == 1 {
        d == Decision::Adopt(found[0])
    } else {
        d matches Decision::Duplicated(all) && all@ == found
    }
}

/// Every position `candidates` gives is a candidate: an adopted rule is never built in,
/// deleted or unmarked.
pub proof fn lemma_candidates_are_candidates(nodes: Seq<Node>, line: Seq<char>)
    requires
        nodes.len() <= usize::MAX,
    ensures
        forall|k: int|
            0 <= k < candidates(nodes, line).len() ==> {
                let p = #[trigger] candidates(nodes, line)[k];
                p < nodes.len() && candidate(nodes[p as int], line)
            },
    decreases nodes.len(),
{
    if nodes.len() > 0 {
        let rest = nodes.drop_last();
        lemma_candidates_are_candidates(rest, line);
        assert forall|k: int| 0 <= k < candidates(nodes, line).len() implies {
            let p = #[trigger] candidates(nodes, line)[k];
            p < nodes.len() && candidate(nodes[p as int], line)
        } by {
            if k < candidates(rest, line).len() {
                let p = candidates(rest, line)[k];
                assert(candidates(nodes, line)[k] == p);
                assert(rest[p as int] == nodes[p as int]);
            }
        }
    }
}

} // verus!
