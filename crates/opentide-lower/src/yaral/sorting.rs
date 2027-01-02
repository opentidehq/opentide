//! The lines of `events` that are no definition, sorted by where they are tested.
//!
//! What is proved ([`is_sorted`]): once `Lowering::definitions` has said which lines it used,
//! `Lowering::sort_lines` gives each other line one place and no two ([`Place`]): it is a filter of
//! the inputs that it is said of, a key of the join of the two inputs that its sides read, or a
//! condition of the joins; every filter, key and condition is of such a line, in the order of
//! the lines; a filter holds where its line does, and the terms of a key are worth the two
//! sides of its line. So a choice of events meets all those lines exactly where it meets the
//! filters, the keys and the conditions ([`lemma_all_met`]). The terms of a key are what
//! `linked::sides_told` asks of the keys of a join ([`lemma_sides_told`]).
//!
//! A line that reads the fields of an input is a filter of that input alone, and a key is of the
//! inputs whose fields its sides read ([`reads_right`]). A line that compares one field with a
//! literal is always a filter ([`reads_one`]).
//!
//! A filter stands on an input that is there, also where its line reads placeholders alone
//! ([`lands`]).
//!
//! What such a line needs an event of is said (`Lowering::needs_with`: what `needs_of` gives and
//! the input of each field it names, each once), and when it may be a key ([`is_keyable`]).
//!
//! Not proved: that the input of such a line has each of its placeholders, when a line that may
//! lack an event is a filter (`settles`), and what `definitions` does with the others.
use std::collections::BTreeSet;

use opentide_yaral::reading::{Kind, Part, Sign};
use vstd::prelude::*;

use super::absent::within;
#[cfg(verus_keep_ghost)]
use super::absent::{open_need, open_of, sets_kept};
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
use super::compare::grouped_fields;
#[cfg(verus_keep_ghost)]
use super::expr::{
    covered, covered_truth, gives_truth, gives_value, lemma_same_ready, lemma_same_test_ready,
    lemma_still, ready, test_ready,
};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, lemma_fits_fewer, proved_in};
#[cfg(verus_keep_ghost)]
use super::fits::{lemma_input_named, lemma_same_input};
use super::given::{both, listed};
#[cfg(verus_keep_ghost)]
use super::given::{reads_input, some_reads};
#[cfg(verus_keep_ghost)]
use super::linked::{Chained, Said, input_at, shows, sides_told};
#[cfg(verus_keep_ghost)]
use super::marked::{all_had, each_read, has_all_of, lemma_one_has_all, names_in};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::grouped_names;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::Bound;
#[cfg(verus_keep_ghost)]
use super::meaning::{holds, value_in as meant};
#[cfg(verus_keep_ghost)]
use super::needs::{has_need, is_need, needs_told};
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{pointed, preorder};
use super::query::{Conjunct, Events, Pair};
use super::{Ctx, Lowering};
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

/// Where a line is said to go: what it reads, what it needs, and the inputs whose filter it is.
#[verus_verify]
struct Placed {
    reads: BTreeSet<usize>,
    needs: Vec<BTreeSet<usize>>,
    /// Of one input, or of each that has all the variables, unless others have them together too.
    on: Vec<usize>,
    /// Whether it is a filter of those.
    below: bool,
}

verus! {

/// Where a line is tested.
#[cfg(verus_keep_ghost)]
pub(super) enum Place {
    /// It was a definition.
    Used,
    /// It is a filter of these inputs, made on the first of them.
    Below(Seq<usize>),
    /// It is a key of a join.
    Key,
    /// It is a condition of the joins.
    Where,
}

/// The lines that the filters of each input, the keys and the conditions are of, by their number.
#[cfg(verus_keep_ghost)]
#[verifier::ext_equal]
pub(super) struct Sorting {
    pub(super) places: Seq<Place>,
    pub(super) filters: Seq<Seq<int>>,
    pub(super) pairs: Seq<int>,
    pub(super) wheres: Seq<int>,
}

/// How often an input is among the first `n` of some.
pub(super) open spec fn times(on: Seq<usize>, k: int, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        times(on, k, n - 1) + if on[n - 1] == k {
            1nat
        } else {
            0nat
        }
    }
}

/// An input is among some where it is there once or more.
pub(super) proof fn lemma_times(on: Seq<usize>, k: int, n: int)
    requires
        0 <= n <= on.len(),
    ensures
        times(on, k, n) > 0 <==> exists|m: int| 0 <= m < n && #[trigger] on[m] == k,
    decreases n,
{
    if n > 0 {
        lemma_times(on, k, n - 1);
        if times(on, k, n) > 0 && times(on, k, n - 1) == 0 {
            assert(on[n - 1] == k);
        }
    }
}

/// Whether some numbers of lines are those of the lines that `place` says, in their order.
pub(super) open spec fn just_those(js: Seq<int>, n: int, place: spec_fn(int) -> bool) -> bool {
    &&& forall|g: int| 0 <= g < js.len() ==> 0 <= #[trigger] js[g] < n && place(js[g])
    &&& forall|g: int, h: int| 0 <= g < h < js.len() ==> #[trigger] js[g] <= #[trigger] js[h]
    &&& forall|i: int| 0 <= i < n && #[trigger] place(i) ==> js.contains(i)
}

/// Whether a line is a filter of an input.
pub(super) open spec fn filters_on(places: Seq<Place>, k: int) -> spec_fn(int) -> bool {
    |i: int| places[i] is Below && among(places[i]->Below_0, k)
}

/// Whether an input is one of some.
pub(super) open spec fn among(on: Seq<usize>, k: int) -> bool {
    exists|m: int| 0 <= m < on.len() && #[trigger] on[m] == k
}

/// Whether the terms of a key are worth the two sides of a line, an equality.
pub(super) open spec fn pair_told(was: Lowering, is: Lowering, pair: Pair, part: Part) -> bool {
    part.is matches Kind::Compare(left, _, right, _) && gives_value(
        was,
        is,
        pair.terms.0,
        *left,
        Ctx::Above,
        0,
    ) && gives_value(was, is, pair.terms.1, *right, Ctx::Above, 0)
}

/// Whether a line is an equality of two sides, by the letter case of both.
pub(super) open spec fn equates(part: Part) -> bool {
    part.is matches Kind::Compare(_, sign, _, nocase) && sign is Eq && !nocase
}

/// Whether a line is of a kind that is proved, and so are its sides where it is an equality.
pub(super) open spec fn line_covered(part: Part) -> bool {
    covered_truth(part, 0) && (equates(part) ==> (part.is matches Kind::Compare(left, _, right, _)
        && covered(*left, 0) && covered(*right, 0)))
}

/// Whether each line that is no definition is.
pub(super) open spec fn lines_covered(l: Lowering, lines: Seq<&Part>, used: Seq<bool>) -> bool {
    proved_in(l) && forall|i: int|
        0 <= i < lines.len() && i < used.len() && !used[i] ==> line_covered(*#[trigger] lines[i])
}

/// Whether the first `n` lines are sorted into what was there and more.
pub(super) open spec fn sorts(
    lines: Seq<&Part>,
    used: Seq<bool>,
    n: int,
    had: Events,
    now: Events,
    by: Sorting,
) -> bool {
    &&& by.places.len() == n
    &&& forall|i: int| 0 <= i < n ==> (#[trigger] by.places[i] is Used) == used[i]
    &&& now.bound == had.bound
    &&& now.filters@.len() == had.filters@.len() && by.filters.len() == had.filters@.len()
    &&& forall|k: int|
        #![trigger by.filters[k]]
        #![trigger now.filters@[k]]
        0 <= k < by.filters.len() ==> just_those(by.filters[k], n, filters_on(by.places, k))
            && now.filters@[k]@.len() == had.filters@[k]@.len() + by.filters[k].len()
            && had.filters@[k]@.is_prefix_of(now.filters@[k]@)
    &&& just_those(by.pairs, n, |i: int| by.places[i] is Key)
    &&& now.pairs@.len() == had.pairs@.len() + by.pairs.len()
    &&& had.pairs@.is_prefix_of(now.pairs@)
    &&& forall|g: int|
        0 <= g < by.pairs.len() ==> equates(*lines[#[trigger] by.pairs[g]])
            && now.pairs@[had.pairs@.len() + g].left != now.pairs@[had.pairs@.len() + g].right
    &&& just_those(by.wheres, n, |i: int| by.places[i] is Where)
    &&& now.wheres@.len() == had.wheres@.len() + by.wheres.len()
    &&& had.wheres@.is_prefix_of(now.wheres@)
    &&& forall|g: int|
        0 <= g < by.wheres.len() ==> now.wheres@[had.wheres@.len() + g].part
            == lines[#[trigger] by.wheres[g]]
}

/// Whether what the lines were sorted into says what they do, in a lowering that has grown.
pub(super) open spec fn sorted_told(
    was: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    by: Sorting,
) -> bool {
    &&& grows(was, is)
    &&& forall|k: int, g: int|
        #![trigger by.filters[k][g]]
        0 <= k < by.filters.len() && 0 <= g < by.filters[k].len() ==> gives_truth(
            was,
            is,
            now.filters@[k]@[had.filters@[k]@.len() + g],
            *lines[by.filters[k][g]],
            Ctx::Below(by.places[by.filters[k][g]]->Below_0[0]),
            0,
        )
    &&& forall|g: int|
        0 <= g < by.pairs.len() ==> pair_told(
            was,
            is,
            now.pairs@[had.pairs@.len() + g],
            *lines[#[trigger] by.pairs[g]],
        )
}

/// Whether the lines are sorted, each that is no definition into one place, and what they were
/// sorted into says what they do.
pub(super) open spec fn is_sorted(
    was: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    used: Seq<bool>,
    had: Events,
    now: Events,
) -> bool {
    exists|by: Sorting| #[trigger]
        sorts(lines, used, lines.len() as int, had, now, by) && (lines_covered(was, lines, used)
            ==> sorted_told(was, is, lines, had, now, by) && reads_right(was, lines, had, now, by))
}

/// Whether a part reads the fields and columns of an input and of no other, if of any.
pub(super) open spec fn reads_only(l: Lowering, part: Part, input: usize) -> bool {
    forall|i: usize| #[trigger] some_reads(l, preorder(part), i) ==> i == input
}

/// Whether a line that reads a field stands on one input, the one whose fields it reads.
pub(super) open spec fn placed_on(l: Lowering, part: Part, on: Seq<usize>) -> bool {
    forall|i: usize| #[trigger] some_reads(l, preorder(part), i) ==> on == seq![i]
}

/// Whether the lowering has an input, and each placeholder is of some of its inputs.
pub(super) open spec fn lands_all(l: Lowering) -> bool {
    0 < l.inputs@.len() <= usize::MAX && all_had(l.placeholders.entries(), l.inputs@.len() as int)
}

/// Whether a filter stands on an input, the first of some.
pub(super) open spec fn lands(l: Lowering, on: Seq<usize>) -> bool {
    lands_all(l) ==> on.len() > 0 && on[0] < l.inputs@.len()
}

/// The input that a part reads is one of the lowering's.
proof fn lemma_reads_below(l: Lowering, parts: Seq<Part>, i: usize)
    ensures
        some_reads(l, parts, i) ==> i < l.inputs@.len(),
{
    if some_reads(l, parts, i) {
        let k = choose|k: int| 0 <= k < parts.len() && reads_input(l, #[trigger] parts[k], i);
        match parts[k].is {
            Kind::Field(path) => lemma_input_named(l, path.of@),
            Kind::Column(table, _) => lemma_input_named(l, "%"@ + table@),
            _ => {},
        }
    }
}

/// Whether each side of a line reads only the input that a key has for it.
pub(super) open spec fn sides_only(l: Lowering, pair: Pair, part: Part) -> bool {
    part.is matches Kind::Compare(left, _, right, _) && reads_only(l, *left, pair.left)
        && reads_only(l, *right, pair.right)
}

/// Whether each filter is on the input that its line reads, and each key of the two that the
/// sides of its line do.
pub(super) open spec fn reads_right(
    l: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    by: Sorting,
) -> bool {
    &&& forall|i: int|
        0 <= i < by.places.len() ==> ((#[trigger] by.places[i]) matches Place::Below(on)
            ==> placed_on(l, *lines[i], on) && lands(l, on))
    &&& forall|g: int|
        0 <= g < by.pairs.len() ==> sides_only(
            l,
            now.pairs@[had.pairs@.len() + g],
            *lines[#[trigger] by.pairs[g]],
        )
    &&& forall|i: int|
        0 <= i < by.places.len() ==> ((#[trigger] by.places[i]) is Key || by.places[i] is Where
            ==> !reads_one(l, *lines[i]))
}

/// Whether a part reads the fields of one input, and names no variable and no group of fields.
/// Such a line is a filter of that input.
pub(super) open spec fn reads_one(l: Lowering, part: Part) -> bool {
    &&& names_in(preorder(part)).len() == 0
    &&& forall|k: int|
        0 <= k < preorder(part).len() ==> !((#[trigger] preorder(part)[k]).is is Word)
    &&& exists|n: usize| #[trigger]
        some_reads(l, preorder(part), n) && forall|i: usize| #[trigger]
            some_reads(l, preorder(part), i) ==> i == n
}

/// The same in a lowering that has grown.
proof fn lemma_one_still(was: Lowering, is: Lowering, part: Part)
    requires
        grows(was, is),
    ensures
        reads_one(is, part) == reads_one(was, part),
{
    lemma_reads_still(was, is, preorder(part));
    if reads_one(was, part) {
        let n = choose|n: usize| #[trigger]
            some_reads(was, preorder(part), n) && forall|i: usize| #[trigger]
                some_reads(was, preorder(part), i) ==> i == n;
        assert(some_reads(is, preorder(part), n));
    }
    if reads_one(is, part) {
        let n = choose|n: usize| #[trigger]
            some_reads(is, preorder(part), n) && forall|i: usize| #[trigger]
                some_reads(is, preorder(part), i) ==> i == n;
        assert(some_reads(was, preorder(part), n));
    }
}

/// A part reads the same inputs in a lowering that has grown.
pub(super) proof fn lemma_reads_still(was: Lowering, is: Lowering, parts: Seq<Part>)
    requires
        grows(was, is),
    ensures
        forall|i: usize|
            #![trigger some_reads(is, parts, i)]
            #![trigger some_reads(was, parts, i)]
            some_reads(is, parts, i) == some_reads(was, parts, i),
{
    assert forall|k: int, i: usize| 0 <= k < parts.len() implies #[trigger] reads_input(
        is,
        parts[k],
        i,
    ) == reads_input(was, parts[k], i) by {
        match parts[k].is {
            Kind::Field(path) => lemma_same_input(was.inputs@, is.inputs@, path.of@, 0),
            Kind::Column(table, _) => lemma_same_input(was.inputs@, is.inputs@, "%"@ + table@, 0),
            _ => {},
        }
    }
    assert forall|i: usize| #[trigger] some_reads(is, parts, i) == some_reads(was, parts, i) by {
        if some_reads(is, parts, i) {
            let k = choose|k: int| 0 <= k < parts.len() && reads_input(is, #[trigger] parts[k], i);
            assert(reads_input(was, parts[k], i));
        }
        if some_reads(was, parts, i) {
            let k = choose|k: int| 0 <= k < parts.len() && reads_input(was, #[trigger] parts[k], i);
            assert(reads_input(is, parts[k], i));
        }
    }
}

/// One line more, whose place is right.
proof fn lemma_reads_more(
    was: Lowering,
    from: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    then: Events,
    a: Sorting,
    b: Sorting,
    n: int,
)
    requires
        grows(was, from),
        0 <= n < lines.len(),
        reads_right(was, lines, had, now, a),
        a.places.len() == n,
        now.pairs@.len() == had.pairs@.len() + a.pairs.len(),
        b.places == a.places.push(b.places[n]),
        b.places[n] matches Place::Below(on) ==> placed_on(from, *lines[n], on) && lands(from, on),
        b.places[n] is Key || b.places[n] is Where ==> !reads_one(from, *lines[n]),
        (b.pairs == a.pairs && then.pairs == now.pairs) || (b.pairs == a.pairs.push(n)
            && then.pairs@.len() == now.pairs@.len() + 1 && then.pairs@.drop_last() == now.pairs@
            && sides_only(from, then.pairs@.last(), *lines[n])),
    ensures
        reads_right(was, lines, had, then, b),
{
    lemma_reads_still(was, from, preorder(*lines[n]));
    lemma_one_still(was, from, *lines[n]);
    assert forall|i: int|
        0 <= i < b.places.len() && ((#[trigger] b.places[i]) is Key
            || b.places[i] is Where) implies !reads_one(was, *lines[i]) by {
        if i < n {
            assert(b.places[i] == a.places[i]);
        }
    }
    if let Kind::Compare(left, _, right, _) = lines[n].is {
        lemma_reads_still(was, from, preorder(*left));
        lemma_reads_still(was, from, preorder(*right));
    }
    assert forall|i: int| 0 <= i < b.places.len() implies ((
    #[trigger] b.places[i]) matches Place::Below(on) ==> placed_on(was, *lines[i], on) && lands(
        was,
        on,
    )) by {
        if i < n {
            assert(b.places[i] == a.places[i]);
        }
    }
    assert forall|g: int| 0 <= g < b.pairs.len() implies sides_only(
        was,
        then.pairs@[had.pairs@.len() + g],
        *lines[#[trigger] b.pairs[g]],
    ) by {
        if g < a.pairs.len() {
            assert(b.pairs[g] == a.pairs[g]);
            if then.pairs != now.pairs {
                assert(then.pairs@.drop_last()[had.pairs@.len() + g] == then.pairs@[had.pairs@.len()
                    + g]);
            }
        }
    }
}

/// All lines that are no definition hold exactly where those do that the filters, the keys and
/// the conditions are of, if each filter has an input to stand on.
pub(super) proof fn lemma_all_met(
    lines: Seq<&Part>,
    used: Seq<bool>,
    had: Events,
    now: Events,
    by: Sorting,
    hold: spec_fn(int) -> bool,
)
    requires
        sorts(lines, used, lines.len() as int, had, now, by),
        forall|i: int|
            0 <= i < lines.len() ==> (#[trigger] by.places[i] matches Place::Below(on) ==> on.len()
                > 0 && on[0] < had.filters@.len()),
    ensures
        (forall|i: int| 0 <= i < lines.len() && !used[i] ==> #[trigger] hold(i)) <==> {
            &&& forall|k: int, g: int|
                0 <= k < by.filters.len() && 0 <= g < by.filters[k].len() ==> hold(
                    #[trigger] by.filters[k][g],
                )
            &&& forall|g: int| 0 <= g < by.pairs.len() ==> hold(#[trigger] by.pairs[g])
            &&& forall|g: int| 0 <= g < by.wheres.len() ==> hold(#[trigger] by.wheres[g])
        },
{
    let n = lines.len() as int;
    let key = |i: int| by.places[i] is Key;
    let other = |i: int| by.places[i] is Where;
    if forall|i: int| 0 <= i < n && !used[i] ==> #[trigger] hold(i) {
        assert forall|k: int, g: int|
            0 <= k < by.filters.len() && 0 <= g < by.filters[k].len() implies hold(
            #[trigger] by.filters[k][g],
        ) by {
            let i = by.filters[k][g];
            assert(filters_on(by.places, k)(i));
            assert(!(by.places[i] is Used));
        }
        assert forall|g: int| 0 <= g < by.pairs.len() implies hold(#[trigger] by.pairs[g]) by {
            assert(key(by.pairs[g]));
            assert(!(by.places[by.pairs[g]] is Used));
        }
        assert forall|g: int| 0 <= g < by.wheres.len() implies hold(#[trigger] by.wheres[g]) by {
            assert(other(by.wheres[g]));
            assert(!(by.places[by.wheres[g]] is Used));
        }
    }
    if (forall|k: int, g: int|
        0 <= k < by.filters.len() && 0 <= g < by.filters[k].len() ==> hold(
            #[trigger] by.filters[k][g],
        )) && (forall|g: int| 0 <= g < by.pairs.len() ==> hold(#[trigger] by.pairs[g])) && (forall|
        g: int,
    |
        0 <= g < by.wheres.len() ==> hold(#[trigger] by.wheres[g])) {
        assert forall|i: int| 0 <= i < n && !used[i] implies #[trigger] hold(i) by {
            match by.places[i] {
                Place::Used => {},
                Place::Below(on) => {
                    let k = on[0] as int;
                    assert(on[0] == k);
                    assert(among(on, k));
                    assert(filters_on(by.places, k)(i));
                    assert(by.filters[k].contains(i));
                    let g = choose|g: int| 0 <= g < by.filters[k].len() && by.filters[k][g] == i;
                    assert(hold(by.filters[k][g]));
                },
                Place::Key => {
                    assert(key(i));
                    let g = choose|g: int| 0 <= g < by.pairs.len() && by.pairs[g] == i;
                    assert(hold(by.pairs[g]));
                },
                Place::Where => {
                    assert(other(i));
                    let g = choose|g: int| 0 <= g < by.wheres.len() && by.wheres[g] == i;
                    assert(hold(by.wheres[g]));
                },
            }
        }
    }
}

/// A test is still one of its line when more is read, and when it was made of a state after
/// another.
pub(super) proof fn lemma_truth_later(
    was: Lowering,
    from: Lowering,
    to: Lowering,
    is: Lowering,
    r: Predicate,
    more: Predicate,
    part: Part,
    ctx: Ctx,
)
    requires
        proved_in(from),
        gives_truth(from, to, r, part, ctx, 0),
        more.formal() == r.formal(),
        grows(was, from),
        grows(to, is),
    ensures
        gives_truth(was, is, more, part, ctx, 0),
{
    lemma_grows_on(was, from, to);
    lemma_grows_on(was, to, is);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), holds(q, part, 0)]
        fits(is, ctx, q, w, s) && test_ready(was, ctx, q, part, 0) implies true_when(
        w,
        more,
        s,
        holds(q, part, 0),
    ) by {
        lemma_fits_fewer(to, is, ctx, q, w, s);
        lemma_same_test_ready(was, from, ctx, q, part, 0);
        assert(true_when(w, r, s, holds(q, part, 0)));
    }
}

/// The same of a term.
pub(super) proof fn lemma_value_later(
    was: Lowering,
    from: Lowering,
    to: Lowering,
    is: Lowering,
    r: Term,
    more: Term,
    part: Part,
    ctx: Ctx,
)
    requires
        proved_in(from),
        gives_value(from, to, r, part, ctx, 0),
        dressed(more.formal(), r.formal()) || more == r,
        crate::made::plainly(more.formal()),
        grows(was, from),
        grows(to, is),
    ensures
        gives_value(was, is, more, part, ctx, 0),
{
    lemma_grows_on(was, from, to);
    lemma_grows_on(was, to, is);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, 0, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, 0) implies worth(
        w,
        more,
        s,
        meant(q, part, 0, None),
    ) by {
        lemma_fits_fewer(to, is, ctx, q, w, s);
        lemma_same_ready(was, from, ctx, q, part, 0);
        assert(worth(w, r, s, meant(q, part, 0, None)));
        if more != r {
            super::expr::lemma_placed_worth(w, more, r, s, meant(q, part, 0, None));
        }
    }
}

/// What the lines before were sorted into still says what they do.
proof fn lemma_told_later(
    was: Lowering,
    to: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    by: Sorting,
)
    requires
        proved_in(was),
        sorted_told(was, to, lines, had, now, by),
        grows(to, is),
    ensures
        sorted_told(was, is, lines, had, now, by),
{
    lemma_still(was);
    lemma_grows_on(was, to, is);
    assert forall|k: int, g: int|
        #![trigger by.filters[k][g]]
        0 <= k < by.filters.len() && 0 <= g < by.filters[k].len() implies gives_truth(
        was,
        is,
        now.filters@[k]@[had.filters@[k]@.len() + g],
        *lines[by.filters[k][g]],
        Ctx::Below(by.places[by.filters[k][g]]->Below_0[0]),
        0,
    ) by {
        let f = now.filters@[k]@[had.filters@[k]@.len() + g];
        lemma_truth_later(
            was,
            was,
            to,
            is,
            f,
            f,
            *lines[by.filters[k][g]],
            Ctx::Below(by.places[by.filters[k][g]]->Below_0[0]),
        );
    }
    assert forall|g: int| 0 <= g < by.pairs.len() implies pair_told(
        was,
        is,
        now.pairs@[had.pairs@.len() + g],
        *lines[#[trigger] by.pairs[g]],
    ) by {
        let pair = now.pairs@[had.pairs@.len() + g];
        if let Kind::Compare(left, _, right, _) = lines[by.pairs[g]].is {
            lemma_value_later(was, was, to, is, pair.terms.0, pair.terms.0, *left, Ctx::Above);
            lemma_value_later(was, was, to, is, pair.terms.1, pair.terms.1, *right, Ctx::Above);
        }
    }
}

/// One line more, which goes to none of some numbers of lines.
pub(super) proof fn lemma_none_more(
    js: Seq<int>,
    n: int,
    a: spec_fn(int) -> bool,
    b: spec_fn(int) -> bool,
)
    requires
        just_those(js, n, a),
        forall|i: int| 0 <= i < n ==> #[trigger] b(i) == a(i),
        !b(n),
    ensures
        just_those(js, n + 1, b),
{
    assert forall|i: int| 0 <= i < n + 1 && #[trigger] b(i) implies js.contains(i) by {
        assert(a(i));
    }
}

/// One line more, which goes to them, once or more.
pub(super) proof fn lemma_some_more(
    js: Seq<int>,
    more: Seq<int>,
    n: int,
    a: spec_fn(int) -> bool,
    b: spec_fn(int) -> bool,
)
    requires
        just_those(js, n, a),
        0 <= n,
        forall|i: int| 0 <= i < n ==> #[trigger] b(i) == a(i),
        b(n),
        more.len() > js.len(),
        forall|g: int| 0 <= g < js.len() ==> more[g] == js[g],
        forall|g: int| js.len() <= g < more.len() ==> more[g] == n,
    ensures
        just_those(more, n + 1, b),
{
    assert forall|i: int| 0 <= i < n + 1 && #[trigger] b(i) implies more.contains(i) by {
        if i < n {
            assert(a(i));
            let g = choose|g: int| 0 <= g < js.len() && js[g] == i;
            assert(more[g] == i);
        } else {
            assert(more[js.len() as int] == i);
        }
    }
    assert forall|g: int| 0 <= g < more.len() implies 0 <= #[trigger] more[g] < n + 1 && b(
        more[g],
    ) by {
        if g < js.len() {
            assert(a(js[g]));
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < more.len() implies #[trigger] more[g]
        <= #[trigger] more[h] by {
        if h < js.len() {
            assert(js[g] <= js[h]);
        } else if g < js.len() {
            assert(0 <= js[g] < n);
        }
    }
}

} // verus!

/// Adds a test to the filters of some inputs.
#[verus_spec(
    ensures
        final(filters)@.len() == old(filters)@.len(),
        forall|k: int| #![trigger final(filters)@[k]] 0 <= k < old(filters)@.len() ==> {
            &&& final(filters)@[k]@.len() == old(filters)@[k]@.len() + times(on@, k, on@.len() as int)
            &&& old(filters)@[k]@.is_prefix_of(final(filters)@[k]@)
            &&& forall|g: int| old(filters)@[k]@.len() <= g < final(filters)@[k]@.len()
                ==> (#[trigger] final(filters)@[k]@[g]).formal() == made.formal()
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::ptr_arg,
        reason = "Verus reads the vector's contents, not a slice's, through `&mut`"
    )
)]
pub(super) fn filtered_on(filters: &mut Vec<Vec<Predicate>>, on: &[usize], made: &Predicate) {
    let mut m = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m <= on@.len(),
            filters@.len() == old(filters)@.len(),
            forall|k: int| #![trigger filters@[k]] 0 <= k < old(filters)@.len() ==> {
                &&& filters@[k]@.len() == old(filters)@[k]@.len() + times(on@, k, m as int)
                &&& old(filters)@[k]@.is_prefix_of(filters@[k]@)
                &&& forall|g: int| old(filters)@[k]@.len() <= g < filters@[k]@.len()
                    ==> (#[trigger] filters@[k]@[g]).formal() == made.formal()
            },
        decreases on@.len() - m,
    ))]
    while m < on.len() {
        let input = on[m];
        proof_decl! { let ghost before = filters@; }
        if input < filters.len() {
            filters[input].push(made.again());
        }
        m += 1;
        proof! {
            assert forall|k: int| #![trigger filters@[k]] 0 <= k < old(filters)@.len() implies {
                &&& filters@[k]@.len() == old(filters)@[k]@.len() + times(on@, k, m as int)
                &&& old(filters)@[k]@.is_prefix_of(filters@[k]@)
                &&& forall|g: int| old(filters)@[k]@.len() <= g < filters@[k]@.len()
                    ==> (#[trigger] filters@[k]@[g]).formal() == made.formal()
            } by {
                assert(on@[m - 1] == input);
                if k == input {
                    assert(filters@[k]@ == before[k]@.push(filters@[k]@.last()));
                    assert forall|g: int| old(filters)@[k]@.len() <= g < filters@[k]@.len()
                        implies (#[trigger] filters@[k]@[g]).formal() == made.formal() by {
                        if g < before[k]@.len() {
                            assert(filters@[k]@[g] == before[k]@[g]);
                        }
                    }
                } else {
                    assert(filters@[k] == before[k]);
                }
            }
        }
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Sorts the lines that are no definition into filters, keys and the rest.
    #[verus_spec(
        requires
            conjuncts@.len() == used@.len(),
        ensures
            is_sorted(*old(self), *final(self), conjuncts@, used@, *old(out), *final(out)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of it is the proof")
    )]
    pub(super) fn sort_lines<'p>(
        &mut self,
        conjuncts: &[&'p Part],
        used: &[bool],
        out: &mut Events<'p>,
    ) {
        let mut i = 0;
        proof_decl! {
            let ghost was = *self;
            let ghost had = *out;
            let ghost lines = conjuncts@;
            let ghost all = lines_covered(was, lines, used@);
            let ghost mut by = Sorting {
                places: Seq::empty(),
                filters: Seq::new(had.filters@.len(), |k: int| Seq::empty()),
                pairs: Seq::empty(),
                wheres: Seq::empty(),
            };
        }
        proof! { lemma_still(was); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= conjuncts@.len(),
                conjuncts@.len() == used@.len(),
                lines == conjuncts@,
                all == lines_covered(was, lines, used@),
                sorts(lines, used@, i as int, had, *out, by),
                all ==> sorted_told(was, *self, lines, had, *out, by),
                all ==> reads_right(was, lines, had, *out, by),
            decreases conjuncts@.len() - i,
        ))]
        while i < conjuncts.len() {
            let expr = conjuncts[i];
            proof_decl! { let ghost (before, so_far, old_by) = (*self, *out, by); }
            proof! { assert(all && !used@[i as int] ==> line_covered(*lines[i as int])); }
            if used[i] {
                proof! {
                    by = Sorting { places: old_by.places.push(Place::Used), ..old_by };
                    lemma_used_sorts(lines, used@, i as int, had, *out, old_by, by);
                    if all {
                        lemma_reads_more(was, before, lines, had, so_far, *out, old_by, by, i as int);
                    }
                }
                i += 1;
                continue;
            }
            let placed = self.goes_to(expr);
            if placed.below {
                let input = if placed.on.is_empty() {
                    0
                } else {
                    placed.on[0]
                };
                let made = self.truth(expr, Ctx::Below(input), 0);
                // A variable has one name on each input.
                filtered_on(&mut out.filters, placed.on.as_slice(), &made);
                proof! {
                    by = lemma_one_filter(was, before, *self, lines, used@, i as int, had, so_far, *out, old_by, placed.on@, made, all);
                    if all {
                        lemma_reads_more(was, before, lines, had, so_far, *out, old_by, by, i as int);
                    }
                }
                i += 1;
                continue;
            }
            let one = Conjunct {
                part: expr,
                reads: placed.reads,
                needs: placed.needs,
            };
            let keyed = self.may_key(&one);
            let pair = self.pair_of(expr);
            match pair {
                Some(pair) if keyed => {
                    out.pairs.push(pair);
                    proof! {
                        by = Sorting {
                            places: old_by.places.push(Place::Key),
                            pairs: old_by.pairs.push(i as int),
                            ..old_by
                        };
                        lemma_kept_filters(old_by, by, i as int);
                        lemma_kept_rest(old_by, by, i as int);
                        if all {
                            lemma_told_later(was, before, *self, lines, had, so_far, old_by);
                            lemma_pair_later(was, before, *self, pair, *expr);
                            assert(out.pairs@.drop_last() =~= so_far.pairs@);
                            lemma_reads_more(was, before, lines, had, so_far, *out, old_by, by, i as int);
                            lemma_told_more(was, *self, lines, had, so_far, *out, old_by, by, i as int);
                        }
                    }
                }
                _ => {
                    out.wheres.push(one);
                    proof! {
                        by = Sorting {
                            places: old_by.places.push(Place::Where),
                            wheres: old_by.wheres.push(i as int),
                            ..old_by
                        };
                        lemma_kept_filters(old_by, by, i as int);
                        lemma_kept_rest(old_by, by, i as int);
                        if all {
                            lemma_still(before);
                            lemma_reads_more(was, before, lines, had, so_far, *out, old_by, by, i as int);
                            lemma_told_later(was, before, *self, lines, had, so_far, old_by);
                            lemma_told_more(was, *self, lines, had, so_far, *out, old_by, by, i as int);
                        }
                    }
                }
            }
            i += 1;
        }
    }

    /// An equality between two inputs, which is a key of their join.
    #[verus_spec(r =>
        ensures
            r is None ==> *final(self) == *old(self),
            r matches Some(pair) ==> sides_only(*old(self), pair, *expr),
            r matches Some(pair) ==> pair.left != pair.right && equates(*expr) && (
                proved_in(*old(self)) && line_covered(*expr) ==> grows(*old(self), *final(self))
                    && pair_told(*old(self), *final(self), pair, *expr)),
    )]
    pub(super) fn pair_of(&mut self, expr: &Part) -> Option<Pair> {
        let Kind::Compare(left, Sign::Eq, right, false) = &expr.is else {
            return None;
        };
        if self.search {
            return None;
        }
        let (a, b) = (self.only_read(left)?, self.only_read(right)?);
        if a == b {
            return None;
        }
        let at = self.session.place(expr.at);
        proof_decl! { let ghost was = *self; }
        // A key is read over the columns that each side of the join has.
        let first = self.value(left, Ctx::Above, 0);
        proof_decl! { let ghost (mid, one) = (*self, first); }
        let first = first.at(at, &[]);
        let second = self.value(right, Ctx::Above, 0);
        proof_decl! { let ghost two = second; }
        let second = second.at(at, &[]);
        proof! {
            if proved_in(was) && line_covered(*expr) {
                lemma_still(was);
                lemma_still(*self);
                lemma_value_later(was, was, mid, *self, one, first, **left, Ctx::Above);
                lemma_value_later(was, mid, *self, *self, two, second, **right, Ctx::Above);
                lemma_grows_on(was, mid, *self);
            }
        }
        Some(Pair {
            left: a,
            right: b,
            terms: (first, second),
        })
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// Where a line that is no definition goes.
    #[verus_spec(r =>
        ensures
            r.below ==> placed_on(*self, *expr, r.on@) && lands(*self, r.on@),
            reads_one(*self, *expr) ==> r.below,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus does not read let chains")
    )]
    fn goes_to(&self, expr: &Part) -> Placed {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp, vstd::set::group_set_lemmas;
            assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
                reveal(vstd::laws_cmp::obeys_cmp_ord);
            }
        }
        let mut fields = self.fields_of(expr);
        proof_decl! { let ghost named = fields@; }
        // `ip` and the like stand for fields without a variable.
        if names_group(expr) {
            if let Some(input) = self.input_named("") {
                fields.insert(input);
            }
        }
        let own = self.reads_of(expr);
        let reads = both(&own, &fields);
        let needs = self.needs_with(expr, &fields);
        let first = listed(&fields);
        let on = if first.is_empty() {
            self.said_of(expr)
        } else {
            vec![first[0]]
        };
        let input = if on.is_empty() { 0 } else { on[0] };
        let alone = !first.is_empty() || needs.is_empty() || self.settles(input, expr);
        let below = reads.len() < 2 && alone;
        proof! {
            assert forall|i: usize| below && #[trigger] some_reads(*self, preorder(*expr), i) implies on@
                =~= seq![i] by {
                assert(fields@.contains(i));
                assert(first@.contains(i));
                assert(first@.contains(first@[0]));
                assert(fields@.contains(first@[0]));
                assert(reads@.contains(i) && reads@.contains(first@[0]));
                lemma_fewer(reads@, i, first@[0]);
            }
            if reads_one(*self, *expr) {
                let n = choose|n: usize| #[trigger] some_reads(*self, preorder(*expr), n) && forall|i: usize|
                    #[trigger] some_reads(*self, preorder(*expr), i) ==> i == n;
                assert(named.contains(n));
                assert(fields@ == named);
                assert(first@.contains(n));
                assert forall|i: usize| #[trigger] reads@.contains(i) implies i == n by {
                    assert(own@.contains(i) || fields@.contains(i));
                    assert(named.contains(i) || own@.contains(i));
                    assert(some_reads(*self, preorder(*expr), i));
                }
                assert(reads@.contains(n));
                assert(reads@ =~= set![n]);
                assert(below);
            }
            if below && lands_all(*self) {
                if first@.len() > 0 {
                    assert(first@.contains(first@[0]));
                    assert(fields@.contains(first@[0]));
                    lemma_reads_below(*self, preorder(*expr), first@[0]);
                } else {
                    let names = names_in(preorder(*expr));
                    assert forall|a: usize, b: usize| #[trigger] reads@.contains(a) && #[trigger] reads@.contains(b) implies a == b by {
                        lemma_fewer(reads@, a, b);
                    }
                    assert(each_read(*self, names, names.len() as int, reads@)) by {
                        assert forall|k: int| 0 <= k < names.len() implies (self.placeholders.at(#[trigger] names[k]) matches Some(of)
                            ==> exists|i: usize| #[trigger] of.inputs@.contains(i) && reads@.contains(i)) by {
                            if let Some(of) = self.placeholders.at(names[k]) {
                                let i = choose|i: usize| #[trigger] of.inputs@.contains(i) && own@.contains(i);
                                assert(of.inputs@.contains(i) && reads@.contains(i));
                            }
                        }
                    }
                    if on@.len() == 0 {
                        let none = choose|none: Seq<usize>| #[trigger] has_all_of(*self, names, names.len() as int, none) && none.len() == 0;
                        lemma_one_has_all(*self, names, none, reads@);
                    }
                    assert(on@.contains(on@[0]));
                }
            }
        }
        Placed {
            reads,
            needs,
            on,
            below,
        }
    }

    /// The inputs that a line has to have an event of, one of each set.
    #[verus_spec(r =>
        ensures
            btree_set_inv(fields) ==> {
                &&& sets_kept(r@)
                &&& forall|of: Set<usize>| #[trigger]
                    has_need(r@, of) <==> is_need(*self, *expr, of) || is_of_field(fields@, of)
                &&& all_apart(r@)
            },
    )]
    fn needs_with(&self, expr: &Part, fields: &BTreeSet<usize>) -> Vec<BTreeSet<usize>> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp, vstd::set::group_set_lemmas;
            assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
                reveal(vstd::laws_cmp::obeys_cmp_ord);
            }
        }
        let mut needs = self.needs_of(expr);
        let of = listed(fields);
        proof_decl! { let ghost told = needs@; }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>(),
                needs_told(*self, *expr, told),
                needs@.len() == told.len() + n,
                forall|k: int| 0 <= k < told.len() ==> #[trigger] needs@[k] == told[k],
                forall|k: int| #![trigger needs@[k]] told.len() <= k < needs@.len() ==> {
                    &&& btree_set_inv(&needs@[k])
                    &&& needs@[k]@ == set![of@[k - told.len()]]
                },
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp, vstd::set::group_set_lemmas;
            }
            let mut one: BTreeSet<usize> = BTreeSet::new();
            one.insert(of[n]);
            proof! { assert(one@ =~= set![of@[n as int]]); }
            proof_decl! { let ghost had = needs@; }
            needs.push(one);
            proof! {
                assert forall|k: int| #![trigger needs@[k]] told.len() <= k < needs@.len() implies {
                    &&& btree_set_inv(&needs@[k])
                    &&& needs@[k]@ == set![of@[k - told.len()]]
                } by {
                    if k < had.len() {
                        assert(needs@[k] == had[k]);
                    }
                }
            }
            n += 1;
        }
        proof_decl! { let ghost all = needs@; }
        proof! {
            if btree_set_inv(fields) {
                assert forall|s: Set<usize>| #[trigger]
                    has_need(all, s) <==> is_need(*self, *expr, s) || is_of_field(fields@, s) by {
                    if has_need(all, s) {
                        let k = choose|k: int| 0 <= k < all.len() && (#[trigger] all[k])@ == s;
                        if k < told.len() {
                            assert(all[k] == told[k]);
                        } else {
                            assert(all[k]@ == set![of@[k - told.len()]]);
                            let i = of@[k - told.len()];
                            assert(of@.contains(i));
                            assert(fields@.contains(i));
                            assert(is_of_field(fields@, s));
                        }
                    }
                    if is_need(*self, *expr, s) {
                        let k = choose|k: int| 0 <= k < told.len() && (#[trigger] told[k])@ == s;
                        assert(all[k] == told[k]);
                    }
                    if is_of_field(fields@, s) {
                        let i = choose|i: usize| #[trigger] fields@.contains(i) && s == set![i];
                        assert(of@.contains(i));
                        let m = choose|m: int| 0 <= m < of@.len() && of@[m] == i;
                        let k = told.len() + m;
                        assert(all[k]@ == set![of@[k - told.len()]]);
                        assert(has_need(all, s));
                    }
                }
                assert forall|k: int| #![trigger all[k]] 0 <= k < all.len() implies btree_set_inv(&all[k]) by {
                    if k < told.len() {
                        assert(all[k] == told[k]);
                    }
                }
            }
        }
        in_order(needs)
    }

    /// Whether a condition may be a key: a key of a join says nothing of an input that may be
    /// absent, but of the one it is joined by.
    #[verus_spec(r =>
        ensures
            sets_kept(one.needs@) && btree_set_inv(&self.optional) ==> r == is_keyable(
                one.needs@,
                self.optional@,
            ),
    )]
    fn may_key(&self, one: &Conjunct<'_>) -> bool {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let absent = one.open(&self.optional);
        proof! {
            if sets_kept(one.needs@) && btree_set_inv(&self.optional) {
                let of = open_of(one.needs@, self.optional@);
                assert(absent@.map_values(|set: &BTreeSet<usize>| *set) == of);
                if absent@.len() == 1 {
                    assert(of[0] == *absent@[0]);
                    assert(open_need(one.needs@, self.optional@, *absent@[0]));
                }
            }
        }
        absent.is_empty() || (absent.len() == 1 && absent[0].len() == 1)
    }

    /// The input that a side reads, where it reads one and no other.
    #[verus_spec(r =>
        ensures
            r matches Some(input) ==> reads_only(*self, *part, input),
            names_in(preorder(*part)).len() == 0 ==> (r matches Some(input) ==> some_reads(
                *self,
                preorder(*part),
                input,
            )),
            names_in(preorder(*part)).len() == 0 && r is None ==> forall|i: usize|
                !(#[trigger] some_reads(*self, preorder(*part), i) && reads_only(*self, *part, i)),
    )]
    fn only_read(&self, part: &Part) -> Option<usize> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::set::group_set_lemmas;
        }
        let reads = self.reads_of(part);
        let first = listed(&reads);
        if reads.len() == 1 && !first.is_empty() {
            proof! {
                assert forall|i: usize| #[trigger] some_reads(*self, preorder(*part), i) implies i == first@[0] by {
                    assert(reads@.contains(i));
                    assert(first@.contains(first@[0]));
                    lemma_fewer(reads@, i, first@[0]);
                }
                assert(first@.contains(first@[0]));
                assert(reads@.contains(first@[0]));
            }
            Some(first[0])
        } else {
            proof! {
                if names_in(preorder(*part)).len() == 0 {
                    assert forall|i: usize|
                        !(#[trigger] some_reads(*self, preorder(*part), i) && reads_only(*self, *part, i)) by {
                        if some_reads(*self, preorder(*part), i) && reads_only(*self, *part, i) {
                            assert(reads@.contains(i));
                            assert forall|j: usize| reads@.contains(j) implies j == i by {
                                assert(some_reads(*self, preorder(*part), j));
                            }
                            assert(reads@ =~= Set::empty().insert(i));
                            assert(first@.contains(i));
                        }
                    }
                }
            }
            None
        }
    }
}

/// Whether a part names a group of fields, as `ip` does.
#[verus_spec(r =>
    ensures
        (forall|k: int| 0 <= k < preorder(*expr).len() ==> !((#[trigger] preorder(*expr)[k]).is is Word))
            ==> !r,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "Verus does not read let chains")
)]
fn names_group(expr: &Part) -> bool {
    let mut parts = Vec::new();
    parts_of(expr, &mut parts);
    let mut n = 0;
    proof! { assert(pointed(parts@) =~= preorder(*expr)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            pointed(parts@) == preorder(*expr),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(pointed(parts@)[n as int] == *parts@[n as int]); }
        if let Kind::Word(name) = &parts[n].is {
            if is_group(name) {
                return true;
            }
        }
        n += 1;
    }
    false
}

/// Puts sets in the order of their members, each once.
#[verus_spec(r =>
    ensures
        sets_kept(sets@) ==> {
            &&& sets_kept(r@)
            &&& forall|of: Set<usize>| #[trigger] has_need(r@, of) <==> has_need(sets@, of)
            &&& all_apart(r@)
        },
)]
fn in_order(sets: Vec<BTreeSet<usize>>) -> Vec<BTreeSet<usize>> {
    proof_decl! { let ghost all = sets@; }
    let mut left = sets;
    let mut out: Vec<BTreeSet<usize>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            left@.len() <= all.len(),
            left@ == all.take(left@.len() as int),
            sets_kept(all) ==> {
                &&& sets_kept(out@)
                &&& forall|of: Set<usize>| #[trigger]
                    has_need(out@, of) <==> has_need(all.skip(left@.len() as int), of)
                &&& all_apart(out@)
            },
        decreases left@.len(),
    ))]
    while !left.is_empty() {
        proof_decl! { let ghost (rest, had) = (left@, out@); }
        let popped = left.pop();
        proof! { assert(popped is Some); }
        let Some(set) = popped else {
            proof! { assert(false); }
            return out;
        };
        proof! {
            assert(rest.take(rest.len() - 1) =~= all.take(rest.len() - 1));
            assert(set == all[rest.len() - 1]);
            if sets_kept(all) {
                assert(btree_set_inv(&all[rest.len() - 1]));
            }
        }
        put_in_order(&mut out, set);
        proof! {
            if sets_kept(all) {
                let before = all.skip(rest.len() as int);
                let now = all.skip(rest.len() - 1);
                assert(now.len() == before.len() + 1);
                assert(now[0] == set);
                assert forall|of: Set<usize>| #[trigger] has_need(out@, of) <==> has_need(now, of) by {
                    if has_need(now, of) {
                        let k = choose|k: int| 0 <= k < now.len() && (#[trigger] now[k])@ == of;
                        if k > 0 {
                            assert(before[k - 1] == now[k]);
                            assert(has_need(before, of));
                        }
                    }
                    if has_need(before, of) {
                        let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k])@ == of;
                        assert(now[k + 1] == before[k]);
                    }
                    if of == set@ {
                        assert(now[0]@ == of);
                    }
                }
            }
        }
    }
    proof! { assert(all.skip(0) =~= all); }
    out
}

/// Puts a set before the first that is after it, where none has its members.
#[verus_spec(
    ensures
        btree_set_inv(&set) && sets_kept(old(out)@) ==> {
            &&& sets_kept(final(out)@)
            &&& forall|of: Set<usize>| #[trigger]
                has_need(final(out)@, of) <==> of == set@ || has_need(old(out)@, of)
            &&& all_apart(old(out)@) ==> all_apart(final(out)@)
        },
)]
fn put_in_order(out: &mut Vec<BTreeSet<usize>>, set: BTreeSet<usize>) {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp, vstd::set::group_set_lemmas;
        assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= out@.len(),
            out@ == old(out)@,
            btree_set_inv(&set) && sets_kept(out@) ==> forall|k: int|
                0 <= k < n ==> (#[trigger] out@[k])@ != set@,
        decreases out@.len() - n,
    ))]
    while n < out.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            if sets_kept(out@) {
                assert(btree_set_inv(&out@[n as int]));
            }
        }
        if out[n].len() == set.len() && within(&out[n], &set) {
            proof! {
                if btree_set_inv(&set) && sets_kept(out@) {
                    vstd::set_lib::lemma_subset_equality(out@[n as int]@, set@);
                    assert(has_need(out@, set@));
                }
            }
            return;
        }
        n += 1;
    }
    let of = listed(&set);
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= out@.len(),
            out@ == old(out)@,
        decreases out@.len() - at,
    ))]
    while at < out.len() && comes_before(listed(&out[at]).as_slice(), of.as_slice()) {
        at += 1;
    }
    proof_decl! { let ghost (had, added) = (out@, set); }
    out.insert(at, set);
    proof! {
        assert(out@ =~= had.insert(at as int, added));
        if btree_set_inv(&added) && sets_kept(had) {
            assert forall|k: int| #![trigger out@[k]] 0 <= k < out@.len() implies btree_set_inv(&out@[k]) by {
                if k < at {
                    assert(out@[k] == had[k]);
                } else if k > at {
                    assert(out@[k] == had[k - 1]);
                }
            }
            assert forall|of: Set<usize>| #[trigger] has_need(out@, of) <==> of == added@ || has_need(had, of) by {
                assert(out@[at as int] == added);
                if has_need(had, of) {
                    let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k])@ == of;
                    let to = if k < at { k } else { k + 1 };
                    assert(out@[to] == had[k]);
                }
                if has_need(out@, of) && of != added@ {
                    let k = choose|k: int| 0 <= k < out@.len() && (#[trigger] out@[k])@ == of;
                    let from = if k < at { k } else { k - 1 };
                    assert(had[from] == out@[k]);
                }
            }
            if all_apart(had) {
                assert forall|a: int, b: int| 0 <= a < b < out@.len() implies (#[trigger] out@[a])@ != (#[trigger] out@[b])@ by {
                    let from = |k: int| if k < at { k } else { k - 1 };
                    if a != at {
                        assert(out@[a] == had[from(a)]);
                    }
                    if b != at {
                        assert(out@[b] == had[from(b)]);
                    }
                }
            }
        }
    }
}

/// Whether some numbers are before others, as the order of two sets of them says.
// unproved(no-promise): the order of the needs is that of the tests they become, which any
// order would do for
#[verus_spec]
fn comes_before(one: &[usize], other: &[usize]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= one@.len(),
            n <= other@.len(),
        decreases one@.len() - n,
    ))]
    while n < one.len() && n < other.len() {
        if one[n] != other[n] {
            return one[n] < other[n];
        }
        n += 1;
    }
    one.len() < other.len()
}

/// Whether a word is the name of a group of fields: one that the reference lists, and what
/// [`grouped_fields`] finds beside them, which is one in other letters.
#[verus_spec(r =>
    ensures
        grouped_names(name@) is Some ==> r,
        exists|found: Option<Vec<&'static str>>| #[trigger]
            call_ensures(grouped_fields, (name,), found) && r == (found is Some),
)]
fn is_group(name: &str) -> bool {
    grouped_fields(name).is_some()
}

verus! {

/// Whether some inputs are one field's.
pub(super) open spec fn is_of_field(fields: Set<usize>, of: Set<usize>) -> bool {
    exists|i: usize| #[trigger] fields.contains(i) && of == set![i]
}

/// Whether no two sets have the same members.
pub(super) open spec fn all_apart(sets: Seq<BTreeSet<usize>>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < sets.len() ==> (#[trigger] sets[a])@ != (#[trigger] sets[b])@
}

/// Whether a line may be a key, by what it needs: no set of it may be absent as a whole, or one
/// alone, of one input.
pub(super) open spec fn is_keyable(needs: Seq<BTreeSet<usize>>, optional: Set<usize>) -> bool {
    let of = open_of(needs, optional);
    of.len() == 0 || (of.len() == 1 && of[0]@.len() == 1)
}

/// Two members of a set of less than two are one.
proof fn lemma_fewer(set: Set<usize>, a: usize, b: usize)
    requires
        set.len() < 2,
        set.contains(a),
        set.contains(b),
    ensures
        a == b,
{
    broadcast use vstd::set::group_set_lemmas;

    if a != b {
        assert(set.remove(a).contains(b));
        assert(set.remove(a).remove(b).len() < set.remove(a).len());
        assert(set.remove(a).len() < set.len());
    }
}

/// The filters are of the same lines where one more is none.
proof fn lemma_kept_filters(a: Sorting, b: Sorting, n: int)
    requires
        0 <= n,
        a.places.len() == n,
        b.places.len() == n + 1,
        forall|i: int| 0 <= i < n ==> b.places[i] == a.places[i],
        !(b.places[n] is Below),
        b.filters == a.filters,
        forall|k: int|
            0 <= k < a.filters.len() ==> just_those(
                #[trigger] a.filters[k],
                n,
                filters_on(a.places, k),
            ),
    ensures
        forall|k: int|
            0 <= k < b.filters.len() ==> just_those(
                #[trigger] b.filters[k],
                n + 1,
                filters_on(b.places, k),
            ),
{
    assert forall|k: int| 0 <= k < b.filters.len() implies just_those(
        #[trigger] b.filters[k],
        n + 1,
        filters_on(b.places, k),
    ) by {
        assert(just_those(a.filters[k], n, filters_on(a.places, k)));
        lemma_none_more(a.filters[k], n, filters_on(a.places, k), filters_on(b.places, k));
    }
}

/// The keys and the conditions are of the same lines and of the one more where it is one.
proof fn lemma_kept_rest(a: Sorting, b: Sorting, n: int)
    requires
        0 <= n,
        a.places.len() == n,
        b.places.len() == n + 1,
        forall|i: int| 0 <= i < n ==> b.places[i] == a.places[i],
        b.pairs == if b.places[n] is Key {
            a.pairs.push(n)
        } else {
            a.pairs
        },
        b.wheres == if b.places[n] is Where {
            a.wheres.push(n)
        } else {
            a.wheres
        },
        just_those(a.pairs, n, |i: int| a.places[i] is Key),
        just_those(a.wheres, n, |i: int| a.places[i] is Where),
    ensures
        just_those(b.pairs, n + 1, |i: int| b.places[i] is Key),
        just_those(b.wheres, n + 1, |i: int| b.places[i] is Where),
{
    let (ka, kb) = (|i: int| a.places[i] is Key, |i: int| b.places[i] is Key);
    let (wa, wb) = (|i: int| a.places[i] is Where, |i: int| b.places[i] is Where);
    if b.places[n] is Key {
        lemma_some_more(a.pairs, b.pairs, n, ka, kb);
    } else {
        lemma_none_more(a.pairs, n, ka, kb);
    }
    if b.places[n] is Where {
        lemma_some_more(a.wheres, b.wheres, n, wa, wb);
    } else {
        lemma_none_more(a.wheres, n, wa, wb);
    }
}

/// A line that is a definition is sorted nowhere else.
#[verifier::spinoff_prover]
proof fn lemma_used_sorts(
    lines: Seq<&Part>,
    used: Seq<bool>,
    n: int,
    had: Events,
    now: Events,
    a: Sorting,
    b: Sorting,
)
    requires
        0 <= n < used.len(),
        used[n],
        sorts(lines, used, n, had, now, a),
        b == (Sorting { places: a.places.push(Place::Used), ..a }),
    ensures
        sorts(lines, used, n + 1, had, now, b),
{
    lemma_kept_filters(a, b, n);
    lemma_kept_rest(a, b, n);
}

/// The terms of a key say the same when they were made of a state after another.
proof fn lemma_pair_later(was: Lowering, from: Lowering, is: Lowering, pair: Pair, part: Part)
    requires
        proved_in(from),
        grows(was, from),
        pair_told(from, is, pair, part),
    ensures
        pair_told(was, is, pair, part),
{
    if let Kind::Compare(left, _, right, _) = part.is {
        lemma_still(is);
        let (a, b) = (pair.terms.0, pair.terms.1);
        lemma_value_later(was, from, is, is, a, a, *left, Ctx::Above);
        lemma_value_later(was, from, is, is, b, b, *right, Ctx::Above);
    }
}

/// One key or condition more says what its line does beside the others.
proof fn lemma_told_more(
    was: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    then: Events,
    a: Sorting,
    b: Sorting,
    n: int,
)
    requires
        sorted_told(was, is, lines, had, now, a),
        a.places.len() == n,
        b.places == a.places.push(b.places[n]),
        b.filters == a.filters,
        then.filters == now.filters,
        now.pairs@.len() == had.pairs@.len() + a.pairs.len(),
        forall|k: int, g: int|
            0 <= k < a.filters.len() && 0 <= g < a.filters[k].len() ==> 0
                <= #[trigger] a.filters[k][g] < n,
        (b.pairs == a.pairs && then.pairs == now.pairs) || (b.pairs == a.pairs.push(n)
            && then.pairs@ == now.pairs@.push(then.pairs@.last()) && pair_told(
            was,
            is,
            then.pairs@.last(),
            *lines[n],
        )),
    ensures
        sorted_told(was, is, lines, had, then, b),
{
    assert forall|k: int, g: int|
        #![trigger b.filters[k][g]]
        0 <= k < b.filters.len() && 0 <= g < b.filters[k].len() implies gives_truth(
        was,
        is,
        then.filters@[k]@[had.filters@[k]@.len() + g],
        *lines[b.filters[k][g]],
        Ctx::Below(b.places[b.filters[k][g]]->Below_0[0]),
        0,
    ) by {
        assert(0 <= a.filters[k][g] < n);
    }
    assert forall|g: int| 0 <= g < b.pairs.len() implies pair_told(
        was,
        is,
        then.pairs@[had.pairs@.len() + g],
        *lines[#[trigger] b.pairs[g]],
    ) by {
        if g < a.pairs.len() {
            assert(a.pairs[g] == b.pairs[g]);
        }
    }
}

/// One line more, a filter of some inputs.
proof fn lemma_one_filter(
    was: Lowering,
    from: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    used: Seq<bool>,
    n: int,
    had: Events,
    now: Events,
    then: Events,
    a: Sorting,
    on: Seq<usize>,
    made: Predicate,
    all: bool,
) -> (b: Sorting)
    requires
        0 <= n < lines.len(),
        lines.len() == used.len(),
        !used[n],
        sorts(lines, used, n, had, now, a),
        then == (Events { filters: then.filters, ..now }),
        then.filters@.len() == now.filters@.len(),
        forall|k: int|
            #![trigger then.filters@[k]]
            0 <= k < now.filters@.len() ==> {
                &&& then.filters@[k]@.len() == now.filters@[k]@.len() + times(
                    on,
                    k,
                    on.len() as int,
                )
                &&& now.filters@[k]@.is_prefix_of(then.filters@[k]@)
                &&& forall|g: int|
                    now.filters@[k]@.len() <= g < then.filters@[k]@.len() ==> (
                    #[trigger] then.filters@[k]@[g]).formal() == made.formal()
            },
        all ==> proved_in(was) && proved_in(from) && sorted_told(was, from, lines, had, now, a) && (
        on.len() > 0 ==> gives_truth(from, is, made, *lines[n], Ctx::Below(on[0]), 0)) && grows(
            from,
            is,
        ),
    ensures
        sorts(lines, used, n + 1, had, then, b),
        all ==> sorted_told(was, is, lines, had, then, b),
        b.places == a.places.push(Place::Below(on)),
        b.pairs == a.pairs,
{
    let b = Sorting {
        places: a.places.push(Place::Below(on)),
        filters: Seq::new(
            a.filters.len(),
            |k: int| a.filters[k] + Seq::new(times(on, k, on.len() as int), |g: int| n),
        ),
        ..a
    };
    lemma_kept_rest(a, b, n);
    assert forall|k: int|
        #![trigger b.filters[k]]
        #![trigger then.filters@[k]]
        0 <= k < b.filters.len() implies just_those(b.filters[k], n + 1, filters_on(b.places, k))
        && then.filters@[k]@.len() == had.filters@[k]@.len() + b.filters[k].len()
        && had.filters@[k]@.is_prefix_of(then.filters@[k]@) by {
        assert(just_those(a.filters[k], n, filters_on(a.places, k)));
        assert(now.filters@[k]@.is_prefix_of(then.filters@[k]@));
        lemma_times(on, k, on.len() as int);
        let (p, q) = (filters_on(a.places, k), filters_on(b.places, k));
        assert(b.places[n] == Place::Below(on));
        if times(on, k, on.len() as int) > 0 {
            assert(among(on, k));
            assert(b.places[n]->Below_0 == on);
            assert(q(n));
            lemma_some_more(a.filters[k], b.filters[k], n, p, q);
        } else {
            assert(b.filters[k] =~= a.filters[k]);
            lemma_none_more(a.filters[k], n, p, q);
        }
    }
    if all {
        lemma_told_later(was, from, is, lines, had, now, a);
        lemma_still(is);
        assert forall|k: int, g: int|
            #![trigger b.filters[k][g]]
            0 <= k < b.filters.len() && 0 <= g < b.filters[k].len() implies gives_truth(
            was,
            is,
            then.filters@[k]@[had.filters@[k]@.len() + g],
            *lines[b.filters[k][g]],
            Ctx::Below(b.places[b.filters[k][g]]->Below_0[0]),
            0,
        ) by {
            let at = had.filters@[k]@.len() + g;
            assert(now.filters@[k]@.is_prefix_of(then.filters@[k]@));
            assert(just_those(a.filters[k], n, filters_on(a.places, k)));
            if g < a.filters[k].len() {
                assert(b.filters[k][g] == a.filters[k][g]);
                assert(then.filters@[k]@[at] == now.filters@[k]@[at]);
            } else {
                assert(b.filters[k][g] == n);
                lemma_times(on, k, on.len() as int);
                let test = then.filters@[k]@[at];
                assert(test.formal() == made.formal());
                lemma_truth_later(was, from, is, is, made, test, *lines[n], Ctx::Below(on[0]));
            }
        }
    }
    b
}

/// A side of an equality.
pub(super) open spec fn side_of(part: Part, left: bool) -> Part {
    match part.is {
        Kind::Compare(a, _, b, _) => if left {
            *a
        } else {
            *b
        },
        _ => part,
    }
}

/// The input that a side of a key reads.
pub(super) open spec fn input_of_side(pair: Pair, left: bool) -> usize {
    if left {
        pair.left
    } else {
        pair.right
    }
}

/// What the joins ask of the keys (`linked::sides_told`): each side is worth on a row with the
/// columns of its input what the meaning gives for it, where such a row fits what is asked of
/// that input's event and copy alone, with the placeholders that the row has. The columns of
/// the other inputs are not asked of the row (`fits::stands_here`), and a side of fields has its
/// value whatever a placeholder is, so an ordinary equality of two events meets this. One that
/// reads a placeholder beside a field does not: `linked::sides_told` does not say which value
/// the row has of it.
pub(super) proof fn lemma_sides_told(
    was: Lowering,
    is: Lowering,
    l: Lowering,
    lines: Seq<&Part>,
    had: Events,
    events: Events,
    by: Sorting,
    chain: Chained,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    ask: spec_fn(int, bool, Bound, Record) -> Asked,
)
    requires
        proved_in(was),
        sorted_told(was, is, lines, had, events, by),
        had.pairs@.len() == 0,
        by.pairs.len() == events.pairs@.len(),
        forall|m: int, left: bool, k: int, t: Record, u: Tuple, b: Bound|
            #![trigger input_of_side(events.pairs@[m], left), own(k, u, b), shows(input_at(l, chain, k), t, u.row)]
            0 <= m < events.pairs@.len() && 0 <= k < chain.len() && own(k, u, b) && shows(
                input_at(l, chain, k),
                t,
                u.row,
            ) && input_of_side(events.pairs@[m], left) == chain[k].0 ==> {
                let q = ask(m, left, b, t);
                let side = side_of(*lines[by.pairs[m]], left);
                &&& fits(is, Ctx::Above, q, w, Scope { row: t, ..s })
                &&& ready(was, Ctx::Above, q, side, 0)
                &&& (x.side)(m, left, b) == meant(q, side, 0, None)
            },
    ensures
        sides_told(l, events, chain, w, s, own, x),
{
    assert forall|m: int, k: int, t: Record, u: Tuple, b: Bound|
        #![trigger events.pairs@[m], own(k, u, b), shows(input_at(l, chain, k), t, u.row)]
        0 <= m < events.pairs@.len() && 0 <= k < chain.len() && own(k, u, b) && shows(
            input_at(l, chain, k),
            t,
            u.row,
        ) implies {
        let pair = events.pairs@[m];
        &&& pair.left == chain[k].0 ==> worth(
            w,
            pair.terms.0,
            Scope { row: t, ..s },
            (x.side)(m, true, b),
        )
        &&& pair.right == chain[k].0 ==> worth(
            w,
            pair.terms.1,
            Scope { row: t, ..s },
            (x.side)(m, false, b),
        )
    } by {
        let pair = events.pairs@[m];
        let line = *lines[by.pairs[m]];
        assert(events.pairs@[had.pairs@.len() + m] == pair);
        assert(pair_told(was, is, pair, line));
        let at = Scope { row: t, ..s };
        if input_of_side(pair, true) == chain[k].0 {
            let q = ask(m, true, b, t);
            assert(fits(is, Ctx::Above, q, w, at));
            assert(worth(w, pair.terms.0, at, meant(q, side_of(line, true), 0, None)));
        }
        if input_of_side(pair, false) == chain[k].0 {
            let q = ask(m, false, b, t);
            assert(fits(is, Ctx::Above, q, w, at));
            assert(worth(w, pair.terms.1, at, meant(q, side_of(line, false), 0, None)));
        }
    }
}

} // verus!
