//! Every part of a part, in a list, each with the way to it: what the rules
//! that speak of "every" part go through.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Way, part_at};

use crate::part::{Part, parts};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::tall::{lemma_tall, tall};

/// A part, and the way to it.
#[verus_verify]
pub struct Found<'a> {
    /// The part.
    pub part: Part<'a>,
    /// The numbers of the parts to go through.
    pub way: Vec<usize>,
}

verus! {

/// What a way is to the definition.
pub open spec fn way_of(way: Seq<usize>) -> Way {
    way.map_values(|i: usize| i as nat)
}

/// Whether what is in a list is where it says.
pub open spec fn all_there(root: formal::Part, of: Seq<Found<'_>>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> (#[trigger] of[k]).is_at(root)
}

/// Whether a list has the part at a way.
pub open spec fn has(of: Seq<Found<'_>>, way: Way) -> bool {
    exists|k: int| 0 <= k < of.len() && way_of((#[trigger] of[k]).way@) == way
}

/// Whether a list has every part of a part.
pub open spec fn has_all(root: formal::Part, of: Seq<Found<'_>>) -> bool {
    forall|way: Way| #[trigger] part_at(root, way) is Some ==> has(of, way)
}

impl Found<'_> {
    /// Whether it is where it says.
    pub open spec fn is_at(self, root: formal::Part) -> bool {
        part_at(root, way_of(self.way@)) == Some(part_of(self.part))
    }
}

/// A way goes on from where its first part leads.
pub proof fn lemma_way(of: formal::Part, a: Way, b: Way)
    ensures
        part_at(of, a + b) == match part_at(of, a) {
            Some(next) => part_at(next, b),
            None => None,
        },
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).skip(1) =~= a.skip(1) + b);
        if a[0] < formal::parts(of).len() {
            lemma_way(formal::parts(of)[a[0] as int].0, a.skip(1), b);
        }
    }
}

/// The way to a part of the part at a way.
proof fn lemma_next(root: formal::Part, at: Way, of: formal::Part, i: nat)
    requires
        part_at(root, at) == Some(of),
        i < formal::parts(of).len(),
    ensures
        part_at(root, at.push(i)) == Some(formal::parts(of)[i as int].0),
{
    lemma_way(root, at, seq![i]);
    assert(at + seq![i] =~= at.push(i));
    assert(seq![i].skip(1) =~= Seq::empty());
    assert(part_at(of, seq![i]) == part_at(formal::parts(of)[i as int].0, seq![i].skip(1)));
}

} // verus!

/// Adds a part and those it holds, all the way down.
#[verus_spec(
    with Ghost(root): Ghost<formal::Part>
    requires
        part_at(root, way_of(old(way)@)) == Some(part_of(of)),
        all_there(root, old(all)@),
    ensures
        final(way)@ == old(way)@,
        all_there(root, final(all)@),
        old(all)@.len() <= final(all)@.len(),
        final(all)@.take(old(all)@.len() as int) == old(all)@,
        forall|on: Way| #[trigger] part_at(part_of(of), on) is Some ==> has(final(all)@, way_of(old(way)@) + on),
    decreases tall(part_of(of)),
)]
fn walk<'a>(of: Part<'a>, way: &mut Vec<usize>, all: &mut Vec<Found<'a>>) {
    let own = parts(of);
    proof! {
        lemma_tall(part_of(of));
        assert(owns(own@) == formal::parts(part_of(of)));
    }
    all.push(Found {
        part: of,
        way: way.clone(),
    });
    proof_decl! { let ghost before = all@; }
    proof! {
        assert(all@.take(old(all)@.len() as int) =~= old(all)@);
        assert(way_of(before[before.len() - 1].way@) == way_of(old(way)@));
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            owns(own@) == formal::parts(part_of(of)),
            way@ == old(way)@,
            part_at(root, way_of(old(way)@)) == Some(part_of(of)),
            all_there(root, all@),
            old(all)@.len() < before.len() <= all@.len(),
            before.take(old(all)@.len() as int) == old(all)@,
            all@.take(before.len() as int) == before,
            forall|j: int| 0 <= j < own@.len() ==> tall(#[trigger] formal::parts(part_of(of))[j].0) < tall(part_of(of)),
            forall|on: Way| on.len() > 0 && on[0] < i && #[trigger] part_at(part_of(of), on) is Some
                ==> has(all@, way_of(old(way)@) + on),
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        proof_decl! {
            let ghost was = all@;
            let ghost here = way_of(old(way)@);
        }
        proof! {
            lemma_next(root, here, part_of(of), i as nat);
            assert(owns(own@)[i as int].0 == part_of(own@[i as int].part));
        }
        way.push(i);
        proof! { assert(way_of(way@) =~= here.push(i as nat)); }
        proof_with! { Ghost(root) }
        walk(own[i].part, way, all);
        way.pop();
        proof! {
            assert(way@ =~= old(way)@);
            assert(all@.take(before.len() as int) =~= before) by {
                assert forall|k: int| 0 <= k < before.len() implies #[trigger] all@[k] == before[k] by {
                    assert(all@.take(was.len() as int)[k] == was[k]);
                    assert(was.take(before.len() as int)[k] == before[k]);
                }
            }
            assert forall|on: Way| on.len() > 0 && on[0] < i + 1 && #[trigger] part_at(part_of(of), on) is Some
                implies has(all@, here + on) by {
                if on[0] < i {
                    assert(has(was, here + on));
                    let k = choose|k: int| 0 <= k < was.len() && way_of((#[trigger] was[k]).way@) == here + on;
                    assert(all@.take(was.len() as int)[k] == was[k]);
                    assert(way_of(all@[k].way@) == here + on);
                } else {
                    let rest = on.skip(1);
                    assert(part_at(part_of(own@[i as int].part), rest) is Some);
                    assert(here.push(i as nat) + rest =~= here + on);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert(all@.take(old(all)@.len() as int) =~= old(all)@) by {
            assert forall|k: int| 0 <= k < old(all)@.len() implies all@[k] == old(all)@[k] by {
                assert(all@.take(before.len() as int)[k] == before[k]);
                assert(before.take(old(all)@.len() as int)[k] == old(all)@[k]);
            }
        }
        assert forall|on: Way| #[trigger] part_at(part_of(of), on) is Some
            implies has(all@, way_of(old(way)@) + on) by {
            if on.len() == 0 {
                assert(way_of(old(way)@) + on =~= way_of(old(way)@));
                let k = before.len() - 1;
                assert(all@.take(before.len() as int)[k] == before[k]);
                assert(way_of(all@[k].way@) == way_of(old(way)@));
            } else {
                assert(on[0] < own@.len());
            }
        }
    }
}

/// A part and every part in it. It has no limit of its own on how deep they
/// nest: see [`Module`](crate::Module).
#[verus_spec(r =>
    ensures
        all_there(part_of(of), r@),
        has_all(part_of(of), r@),
)]
pub fn all_parts(of: Part<'_>) -> Vec<Found<'_>> {
    let mut all = Vec::new();
    let mut way = Vec::new();
    proof! { assert(way_of(way@) =~= Seq::empty()); }
    proof_with! { Ghost(part_of(of)) }
    walk(of, &mut way, &mut all);
    proof! {
        assert forall|on: Way| #[trigger] part_at(part_of(of), on) is Some implies has(all@, on) by {
            assert(way_of(Seq::<usize>::empty()) + on =~= on);
        }
    }
    all
}
