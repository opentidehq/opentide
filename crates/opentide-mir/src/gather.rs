//! What the rules across a module go through: every part of it, and every open
//! value.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{self, part_holds, speaks_of_the_answer, tells_of_the_answer};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Opens, part_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::texts;

use crate::constant::compare;
use crate::module::*;
use crate::open::opens;
use crate::opened::Opened;
#[cfg(verus_keep_ghost)]
use crate::opened::{one_opened, opened};
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::{Found, all_parts};
#[cfg(verus_keep_ghost)]
use crate::walk::{all_there, has, has_all, way_of};
use crate::well::{self, Verdict};

/// Whether a part can be judged with a box's answer alone.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r == tells_of_the_answer(part_of(of)),
)]
fn tells(of: Part<'_>) -> bool {
    let mut own = Vec::new();
    opens(&mut own, of);
    proof! {
        assert(opened(Seq::<Opened<'_>>::empty()) + formal::opens(part_of(of)) =~= formal::opens(part_of(of)));
        assert(opened(own@).len() == own@.len());
    }
    if !own.is_empty() {
        return false;
    }
    match of {
        Part::Plan(_) | Part::Step(_) => false,
        Part::Predicate(p) => !matches!(p, Predicate::Open(_)),
        Part::Term(x) => match x {
            Term::Param(name) => name.as_str() == "answer",
            Term::Field(..)
            | Term::Held(..)
            | Term::Scalar(..)
            | Term::Now
            | Term::Start
            | Term::End
            | Term::Row
            | Term::Columns
            | Term::Opaque(_)
            | Term::Open(_) => false,
            _ => true,
        },
    }
}

/// Whether what always holds of a box's answer can be said of the answer
/// alone.
#[verus_spec(r =>
    ensures
        r == speaks_of_the_answer(predicate_of(*of)),
)]
fn speaks(of: &Predicate) -> bool {
    let all = all_parts(Part::Predicate(of));
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all_there(formal::Part::Predicate(predicate_of(*of)), all@),
            forall|k: int| 0 <= k < i ==> tells_of_the_answer(part_of((#[trigger] all@[k]).part)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if !tells(all[i].part) {
            proof! {
                reveal(speaks_of_the_answer);
                assert(all@[i as int].is_at(formal::Part::Predicate(predicate_of(*of))));
            }
            return false;
        }
        i += 1;
    }
    proof! {
        reveal(speaks_of_the_answer);
        let root = formal::Part::Predicate(predicate_of(*of));
        assert forall|way: formal::Way| #[trigger] part_at(root, way) is Some implies tells_of_the_answer(part_at(root, way)->0) by {
            if part_at(root, way) is Some {
                assert(has(all@, way));
                let k = choose|k: int| 0 <= k < all@.len() && way_of((#[trigger] all@[k]).way@) == way;
                assert(all@[k].is_at(root));
            }
        }
    }
    true
}

/// The box a part calls.
#[verus_spec(r =>
    ensures
        match r {
            Some(call) => formed::call_of(part_of(of)) == Some(opaque_of(*call)),
            None => formed::call_of(part_of(of)) is None,
        },
)]
fn call_of(of: Part<'_>) -> Option<&Opaque> {
    match of {
        Part::Plan(Plan::Opaque { call, .. }) => Some(call),
        Part::Term(Term::Opaque(call)) => Some(call),
        _ => None,
    }
}

/// What is wrong with a part, or with what it says of its box's answer.
#[verus_spec(r =>
    ensures
        r is Ok <==> part_holds(module_of(*m), part_of(of)),
)]
fn rules(m: &Module, of: Part<'_>) -> Verdict {
    well::part(m, of)?;
    if let Some(call) = call_of(of) {
        proof! { assert(opaque_of(*call).name == call.name@); }
        if let Some(p) = &call.holds {
            if !speaks(p) {
                return Err("what always holds of an answer speaks of something else");
            }
        }
    }
    Ok(())
}

/// The first part of some with which something is wrong, and what.
#[verus_spec(r =>
    ensures
        r is Ok <==> forall|k: int| 0 <= k < all@.len() ==> part_holds(module_of(*m), part_of((#[trigger] all@[k]).part)),
        r matches Err((i, _)) ==> i < all@.len(),
)]
pub(crate) fn all_well(m: &Module, all: &Vec<Found<'_>>) -> Result<(), (usize, &'static str)> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> part_holds(module_of(*m), part_of((#[trigger] all@[k]).part)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if let Err(says) = rules(m, all[i].part) {
            return Err((i, says));
        }
        i += 1;
    }
    Ok(())
}

verus! {

/// Whether some part of these holds an open value.
pub open spec fn some_holds(all: Seq<Found<'_>>, o: (Seq<char>, Option<nat>)) -> bool {
    exists|k: int|
        0 <= k < all.len() && formal::opens(part_of((#[trigger] all[k]).part)).contains(o)
}

/// What is in one list or the other is in both together.
pub(crate) proof fn lemma_in_either(a: Opens, b: Opens)
    ensures
        forall|o: (Seq<char>, Option<nat>)| #[trigger]
            (a + b).contains(o) <==> a.contains(o) || b.contains(o),
{
    assert forall|o: (Seq<char>, Option<nat>)| #[trigger]
        (a + b).contains(o) <==> a.contains(o) || b.contains(o) by {
        if a.contains(o) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == o;
            assert((a + b)[i] == o);
        }
        if b.contains(o) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == o;
            assert((a + b)[a.len() + i] == o);
        }
    }
}

} // verus!

/// Adds the open values of some parts.
#[verus_spec(
    ensures
        forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(final(to)@).contains(o)
            <==> opened(old(to)@).contains(o) || some_holds(all@, o),
)]
pub(crate) fn add_opens<'a>(to: &mut Vec<Opened<'a>>, all: &Vec<Found<'a>>) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(to@).contains(o)
                <==> opened(old(to)@).contains(o) || some_holds(all@.take(i as int), o),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost was = opened(to@); }
        opens(to, all[i].part);
        proof! {
            let own = formal::opens(part_of(all@[i as int].part));
            lemma_in_either(was, own);
            let (less, more) = (all@.take(i as int), all@.take(i + 1));
            assert forall|o: (Seq<char>, Option<nat>)| some_holds(more, o) <==> some_holds(less, o) || own.contains(o) by {
                if some_holds(less, o) {
                    let k = choose|k: int| 0 <= k < less.len() && formal::opens(part_of((#[trigger] less[k]).part)).contains(o);
                    assert(more[k] == less[k]);
                }
                if own.contains(o) {
                    assert(more[i as int] == all@[i as int]);
                }
                if some_holds(more, o) {
                    let k = choose|k: int| 0 <= k < more.len() && formal::opens(part_of((#[trigger] more[k]).part)).contains(o);
                    if k < i {
                        assert(less[k] == more[k]);
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(all@.take(all@.len() as int) =~= all@); }
}

verus! {

/// Whether open values with one `id` have as many candidates, two or more.
pub open spec fn agree(of: Opens) -> bool {
    &&& forall|a: (Seq<char>, Option<nat>), b: (Seq<char>, Option<nat>)| #[trigger]
        of.contains(a) && #[trigger] of.contains(b) && a.0 == b.0 ==> a.1 == b.1
    &&& forall|a: (Seq<char>, Option<nat>)| #[trigger]
        of.contains(a) ==> (a.1 matches Some(n) ==> n >= 2)
}

} // verus!

/// The open value that is wrong, and why.
type Wrong<'a> = (&'a String, &'static str);

verus! {

/// Whether open values stand in the order of their `id`, each `id` once.
spec fn in_line(of: Seq<Opened<'_>>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < of.len() ==> texts((#[trigger] of[i]).id@, (#[trigger] of[j]).id@) is Before
}

/// Whether one stands before all from a place on.
spec fn before_all(one: Opened<'_>, of: Seq<Opened<'_>>, from: int) -> bool {
    forall|k: int| from <= k < of.len() ==> texts(one.id@, (#[trigger] of[k]).id@) is Before
}

/// Whether each has two candidates or more.
spec fn enough(of: Seq<Opened<'_>>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> ((#[trigger] of[k]).many matches Some(n) ==> n >= 2)
}

/// Whether two lists hold open values that don't agree.
spec fn clash(a: Seq<Opened<'_>>, b: Seq<Opened<'_>>) -> bool {
    exists|i: int, j: int|
        0 <= i < a.len() && 0 <= j < b.len() && one_opened(#[trigger] a[i]).0 == one_opened(
            #[trigger] b[j],
        ).0 && one_opened(a[i]).1 != one_opened(b[j]).1
}

/// A list with one more.
proof fn lemma_one_more(of: Seq<Opened<'_>>, one: Opened<'_>)
    ensures
        forall|o: (Seq<char>, Option<nat>)| #[trigger]
            opened(of.push(one)).contains(o) <==> opened(of).contains(o) || o == one_opened(one),
{
    assert(opened(of.push(one)) =~= opened(of).push(one_opened(one)));
    assert forall|o: (Seq<char>, Option<nat>)| #[trigger]
        opened(of.push(one)).contains(o) <==> opened(of).contains(o) || o == one_opened(one) by {
        let (less, more) = (opened(of), opened(of).push(one_opened(one)));
        if less.contains(o) {
            let k = choose|k: int| 0 <= k < less.len() && less[k] == o;
            assert(more[k] == o);
        }
        if o == one_opened(one) {
            assert(more[less.len() as int] == o);
        }
        if more.contains(o) {
            let k = choose|k: int| 0 <= k < more.len() && more[k] == o;
            if k < less.len() {
                assert(less[k] == o);
            }
        }
    }
}

/// The part of a list up to a place, and one further.
proof fn lemma_one_further(of: Seq<Opened<'_>>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        forall|o: (Seq<char>, Option<nat>)| #[trigger]
            opened(of.take(i + 1)).contains(o) <==> opened(of.take(i)).contains(o) || o
                == one_opened(of[i]),
{
    assert(of.take(i + 1) =~= of.take(i).push(of[i]));
    lemma_one_more(of.take(i), of[i]);
}

/// Open values in line agree.
proof fn lemma_in_line(of: Seq<Opened<'_>>)
    requires
        in_line(of),
        enough(of),
    ensures
        agree(opened(of)),
{
    let all = opened(of);
    assert forall|a: (Seq<char>, Option<nat>), b: (Seq<char>, Option<nat>)| #[trigger]
        all.contains(a) && #[trigger] all.contains(b) && a.0 == b.0 implies a.1 == b.1 by {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == a;
        let j = choose|j: int| 0 <= j < all.len() && all[j] == b;
        lemma_texts(of[i].id@, of[j].id@);
        lemma_texts(of[j].id@, of[i].id@);
        if i < j {
            assert(texts(of[i].id@, of[j].id@) is Before);
        } else if j < i {
            assert(texts(of[j].id@, of[i].id@) is Before);
        }
    }
    assert forall|a: (Seq<char>, Option<nat>)| #[trigger] all.contains(a) implies (a.1 matches Some(
        n,
    ) ==> n >= 2) by {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == a;
        assert(of[i].many matches Some(n) ==> n >= 2);
    }
}

} // verus!

/// Two lists in line as one, an open value that is in both once.
#[verus_spec(r =>
    requires
        in_line(a@),
        in_line(b@),
        enough(a@),
        enough(b@),
    ensures
        match r {
            Ok(all) => {
                &&& in_line(all@)
                &&& enough(all@)
                &&& forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(all@).contains(o)
                    <==> opened(a@).contains(o) || opened(b@).contains(o)
            },
            Err(_) => clash(a@, b@),
        },
)]
fn together<'a>(a: &Vec<Opened<'a>>, b: &Vec<Opened<'a>>) -> Result<Vec<Opened<'a>>, Wrong<'a>> {
    let mut all: Vec<Opened<'a>> = Vec::new();
    let (mut i, mut j): (usize, usize) = (0, 0);
    proof! {
        assert(opened(all@) =~= Seq::empty());
        assert(opened(a@.take(0)) =~= Seq::empty());
        assert(opened(b@.take(0)) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            j <= b@.len(),
            in_line(a@),
            in_line(b@),
            enough(a@),
            enough(b@),
            in_line(all@),
            enough(all@),
            forall|k: int| 0 <= k < all@.len() ==> before_all(#[trigger] all@[k], a@, i as int),
            forall|k: int| 0 <= k < all@.len() ==> before_all(#[trigger] all@[k], b@, j as int),
            forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(all@).contains(o)
                <==> opened(a@.take(i as int)).contains(o) || opened(b@.take(j as int)).contains(o),
        decreases a@.len() - i + b@.len() - j,
    ))]
    while i < a.len() || j < b.len() {
        let order = if i == a.len() {
            Ordering::Greater
        } else if j == b.len() {
            Ordering::Less
        } else {
            compare(a[i].id.as_str(), b[j].id.as_str())
        };
        proof! {
            if i < a@.len() && j < b@.len() {
                lemma_texts(a@[i as int].id@, b@[j as int].id@);
            }
        }
        let next = match order {
            Ordering::Less | Ordering::Equal => a[i],
            Ordering::Greater => b[j],
        };
        if matches!(order, Ordering::Equal) {
            let same = match (a[i].many, b[j].many) {
                (Some(one), Some(other)) => one == other,
                (None, None) => true,
                _ => false,
            };
            if !same {
                proof! {
                    assert(one_opened(a@[i as int]).0 == one_opened(b@[j as int]).0);
                }
                return Err((
                    a[i].id,
                    "open values with one `id` have lists of different lengths",
                ));
            }
        }
        let (past_a, past_b) = (
            !matches!(order, Ordering::Greater),
            !matches!(order, Ordering::Less),
        );
        proof! {
            lemma_one_more(all@, next);
            if past_a {
                lemma_one_further(a@, i as int);
            }
            if past_b {
                lemma_one_further(b@, j as int);
            }
            assert forall|k: int| i + (if past_a { 1int } else { 0 }) <= k < a@.len() implies texts(
                next.id@,
                (#[trigger] a@[k]).id@,
            ) is Before by {
                if !past_a && i < k {
                    lemma_texts_go_on(next.id@, a@[i as int].id@, a@[k].id@);
                }
            }
            assert forall|k: int| j + (if past_b { 1int } else { 0 }) <= k < b@.len() implies texts(
                next.id@,
                (#[trigger] b@[k]).id@,
            ) is Before by {
                if !past_b && j < k {
                    lemma_texts_go_on(next.id@, b@[j as int].id@, b@[k].id@);
                }
            }
        }
        all.push(next);
        if past_a {
            i += 1;
        }
        if past_b {
            j += 1;
        }
    }
    proof! {
        assert(a@.take(a@.len() as int) =~= a@);
        assert(b@.take(b@.len() as int) =~= b@);
    }
    Ok(all)
}

/// The open values between two places in line, each once. A list is halved and
/// put together again, so the work grows a little faster than its length, not
/// with its square.
#[verus_spec(r =>
    requires
        from < to <= of@.len(),
    ensures
        match r {
            Ok(all) => {
                &&& in_line(all@)
                &&& enough(all@)
                &&& forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(all@).contains(o)
                    <==> opened(of@.subrange(from as int, to as int)).contains(o)
            },
            Err(_) => !agree(opened(of@)),
        },
    decreases to - from,
)]
fn lined_up<'a>(
    of: &Vec<Opened<'a>>,
    from: usize,
    to: usize,
) -> Result<Vec<Opened<'a>>, Wrong<'a>> {
    if to - from == 1 {
        let one = of[from];
        proof! { assert(opened(of@)[from as int] == one_opened(one)); }
        if let Some(n) = one.many {
            if n < 2 {
                proof! { assert(opened(of@).contains(one_opened(one))); }
                return Err((one.id, "an open value has fewer than two candidates"));
            }
        }
        let all = vec![one];
        proof! { assert(all@ =~= of@.subrange(from as int, to as int)); }
        return Ok(all);
    }
    let middle = from + (to - from) / 2;
    let a = lined_up(of, from, middle)?;
    let b = lined_up(of, middle, to)?;
    let all = together(&a, &b);
    proof! {
        let (first, second) = (of@.subrange(from as int, middle as int), of@.subrange(middle as int, to as int));
        assert(opened(of@.subrange(from as int, to as int)) =~= opened(first) + opened(second));
        lemma_in_either(opened(first), opened(second));
        if all is Err {
            let (i, j) = choose|i: int, j: int|
                0 <= i < a@.len() && 0 <= j < b@.len() && one_opened(#[trigger] a@[i]).0 == one_opened(#[trigger] b@[j]).0
                    && one_opened(a@[i]).1 != one_opened(b@[j]).1;
            let (one, other) = (one_opened(a@[i]), one_opened(b@[j]));
            assert(opened(a@)[i] == one);
            assert(opened(b@)[j] == other);
            assert(opened(a@).contains(one) && opened(b@).contains(other));
            lemma_among(of@, from as int, middle as int, one);
            lemma_among(of@, middle as int, to as int, other);
        }
    }
    all
}

verus! {

/// What is in a part of a list is in the list.
proof fn lemma_among(of: Seq<Opened<'_>>, from: int, to: int, o: (Seq<char>, Option<nat>))
    requires
        0 <= from <= to <= of.len(),
        opened(of.subrange(from, to)).contains(o),
    ensures
        opened(of).contains(o),
{
    let part = opened(of.subrange(from, to));
    let k = choose|k: int| 0 <= k < part.len() && part[k] == o;
    assert(opened(of)[from + k] == o);
}

} // verus!

/// An open value that doesn't agree with another, or has too few candidates,
/// and why.
#[verus_spec(r =>
    ensures
        r is None <==> agree(opened(of@)),
)]
pub(crate) fn disagrees<'a>(of: &Vec<Opened<'a>>) -> Option<Wrong<'a>> {
    if of.is_empty() {
        proof! { assert(opened(of@) =~= Seq::empty()); }
        return None;
    }
    let line = lined_up(of, 0, of.len());
    proof! {
        if let Ok(ref line) = line {
            assert(of@.subrange(0, of@.len() as int) =~= of@);
            lemma_in_line(line@);
            let (line, all) = (opened(line@), opened(of@));
            assert forall|a: (Seq<char>, Option<nat>), b: (Seq<char>, Option<nat>)| #[trigger]
                all.contains(a) && #[trigger] all.contains(b) && a.0 == b.0 implies a.1 == b.1 by {
                assert(line.contains(a) && line.contains(b));
            }
            assert forall|a: (Seq<char>, Option<nat>)| #[trigger] all.contains(a) implies (a.1 matches Some(n) ==> n >= 2) by {
                assert(line.contains(a));
            }
        }
    }
    line.err()
}
