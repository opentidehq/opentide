//! What the lines of `events` that assign placeholders are made into: which input has which
//! placeholder by which line, and the columns and tests that say so.
//!
//! What is proved, of `Lowering::definitions` ([`definitions_told`]). An input has a placeholder
//! just where one of the steps of `given::steps_of` gives it to the input, by the condition of that
//! step ([`marks`]): what is found of its type and its zero value, which events may be absent, and
//! the order of its inputs change none of that ([`same_marks`]). Each step that gives a
//! placeholder writes the column `$ph.` and its name on its input, and each other step a filter of
//! its input, in the order of the steps, and there is no other ([`writes`]). The column is worth the
//! other side of the line, and the filter holds where the line does ([`writes_told`]).
//! So each line `$x = $e.field` gives `$x` to the input of `$e`, or is a filter there, of an input
//! that has it by an earlier step ([`lemma_line_marked`]).
//!
//! The columns and filters are said of the lowering `mid`, which has the placeholders. That those
//! are the placeholders which are handed on (`is`) is said only where each side and line of a step
//! is of a kind that is proved ([`steps_covered`], by `fits::grows`): nothing is known of what
//! `Lowering::value` does to a lowering for another. So for a query with such a line, the marks
//! are those of the lowering in between alone.
//!
//! Left out: which zero value and type are found, which inputs may be absent, and when a placeholder
//! is `apart`.
//!
//! Ghost only.

use opentide_core::ByteSpan;
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Line, Part};
use vstd::prelude::*;
use vstd::std_specs::btree::btree_set_inv;

use super::exists::{counted_input, lacks, lemma_lacks_alike, stands_on};
use super::expr::{covered, covered_truth, gives_truth, gives_value};
use super::fits::{grows, proved_in};
use super::given::{
    Side, Step, are_steps, gives_field, has_sides, is_held, is_ready, is_said, lemma_giver,
    lemma_line_said, side_right, step_right, steps_right,
};
use super::joins::kept_well;
use super::named::lemma_same_at;
use super::query::Events;
use super::sorting::{
    just_those, lemma_none_more, lemma_some_more, lemma_truth_later, lemma_value_later,
};
use super::variables::zeros_known;
use super::{Ctx, Lowering, Placeholder};
use crate::form::{Predicate, Term};

verus! {

// ---- Which input has which placeholder
/// Whether a step gives a placeholder to an input.
pub(super) open spec fn gives_to(
    sides: Seq<Side>,
    steps: Seq<Step>,
    k: int,
    name: Text,
    input: usize,
) -> bool {
    &&& 0 <= k < steps.len()
    &&& steps[k].gives
    &&& steps[k].input == input
    &&& steps[k].side < sides.len()
    &&& sides[steps[k].side as int].name@ == name
}

/// The condition of a step.
pub(super) open spec fn condition_of(sides: Seq<Side>, steps: Seq<Step>, k: int) -> usize {
    sides[steps[k].side as int].condition
}

/// Whether one of the first `n` steps gives a placeholder to an input by a condition.
pub(super) open spec fn given_up_to(
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
    name: Text,
    input: usize,
    by: usize,
) -> bool {
    exists|k: int|
        k < n && #[trigger] gives_to(sides, steps, k, name, input) && condition_of(sides, steps, k)
            == by
}

/// Whether some placeholder is there with an input.
pub(super) open spec fn has_mark(
    all: Seq<(String, Placeholder)>,
    name: Text,
    input: usize,
) -> bool {
    exists|a: int|
        0 <= a < all.len() && (#[trigger] all[a]).0@ == name && all[a].1.by@.contains_key(input)
}

/// Whether the placeholders are those that the first `n` steps give, each with the inputs that
/// they give it to and the condition of the step.
pub(super) open spec fn marks(
    all: Seq<(String, Placeholder)>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
) -> bool {
    &&& forall|a: int, b: int|
        0 <= a < b < all.len() ==> (#[trigger] all[a]).0@ != (#[trigger] all[b]).0@
    &&& forall|a: int| 0 <= a < all.len() ==> kept_well((#[trigger] all[a]).1)
    &&& forall|a: int, i: usize|
        0 <= a < all.len() && #[trigger] all[a].1.by@.contains_key(i) ==> given_up_to(
            sides,
            steps,
            n,
            all[a].0@,
            i,
            all[a].1.by@[i],
        )
    &&& forall|k: int, name: Text, i: usize|
        k < n && #[trigger] gives_to(sides, steps, k, name, i) ==> has_mark(all, name, i)
}

/// Whether a placeholder has an input, and each is one of so many.
pub(super) open spec fn had_by(of: Placeholder, many: int) -> bool {
    &&& exists|i: usize| #[trigger] of.inputs@.contains(i)
    &&& forall|i: usize| #[trigger] of.inputs@.contains(i) ==> i < many
}

/// Whether that is so of each.
pub(super) open spec fn all_had(all: Seq<(String, Placeholder)>, many: int) -> bool {
    forall|a: int| 0 <= a < all.len() ==> had_by((#[trigger] all[a]).1, many)
}

pub(super) proof fn lemma_same_had(
    a: Seq<(String, Placeholder)>,
    b: Seq<(String, Placeholder)>,
    many: int,
)
    requires
        all_had(a, many),
        same_marks(a, b),
    ensures
        all_had(b, many),
{
    assert forall|k: int| 0 <= k < b.len() implies had_by((#[trigger] b[k]).1, many) by {
        assert(had_by(a[k].1, many));
        let i = choose|i: usize| #[trigger] a[k].1.inputs@.contains(i);
        assert(b[k].1.inputs@.contains(i));
        assert forall|i: usize| #[trigger] b[k].1.inputs@.contains(i) implies i < many by {
            assert(a[k].1.inputs@.contains(i));
        }
    }
}

/// One input more, of one that is there or of a new one.
pub(super) proof fn lemma_one_had(
    had: Seq<(String, Placeholder)>,
    mid: Seq<(String, Placeholder)>,
    now: Seq<(String, Placeholder)>,
    a: int,
    input: usize,
    many: int,
)
    requires
        all_had(had, many),
        0 <= a < mid.len(),
        mid == had || (a <= had.len() && mid == had.insert(a, mid[a]) && mid[a].1.inputs@.len()
            == 0),
        now == mid.update(a, now[a]),
        now[a].1.inputs@ == mid[a].1.inputs@.push(input),
        input < many,
    ensures
        all_had(now, many),
{
    assert forall|k: int| 0 <= k < now.len() implies had_by((#[trigger] now[k]).1, many) by {
        if k == a {
            let inputs = now[a].1.inputs@;
            assert(inputs[inputs.len() - 1] == input);
            assert(inputs.contains(input));
            assert forall|i: usize| #[trigger] inputs.contains(i) implies i < many by {
                let m = choose|m: int| 0 <= m < inputs.len() && inputs[m] == i;
                if m < mid[a].1.inputs@.len() {
                    assert(mid[a].1.inputs@[m] == i);
                    assert(mid[a].1.inputs@.contains(i));
                    assert(had_by(had[a].1, many));
                }
            }
        } else {
            assert(now[k] == mid[k]);
            let b = if mid == had || k < a {
                k
            } else {
                k - 1
            };
            assert(mid[k] == had[b]);
            assert(had_by(had[b].1, many));
        }
    }
}

// ---- Which inputs have all placeholders of a part
/// The variables of some parts that are no fields.
pub(super) open spec fn names_in(parts: Seq<Part>) -> Seq<Text>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else if let Kind::Variable(name) = parts.last().is {
        names_in(parts.drop_last()).push(name@)
    } else {
        names_in(parts.drop_last())
    }
}

/// Whether one of the first `n` names is a placeholder.
pub(super) open spec fn some_known(l: Lowering, names: Seq<Text>, n: int) -> bool {
    exists|k: int| 0 <= k < n && l.placeholders.at(#[trigger] names[k]) is Some
}

/// Whether an input has each of the first `n` names that is a placeholder.
pub(super) open spec fn has_each(l: Lowering, names: Seq<Text>, n: int, i: usize) -> bool {
    forall|k: int|
        0 <= k < n ==> (l.placeholders.at(#[trigger] names[k]) matches Some(of)
            ==> of.inputs@.contains(i))
}

/// Whether, for each of the first `n` names that is a placeholder, some input of a set has it.
pub(super) open spec fn each_read(
    l: Lowering,
    names: Seq<Text>,
    n: int,
    reads: Set<usize>,
) -> bool {
    forall|k: int|
        0 <= k < n ==> (l.placeholders.at(#[trigger] names[k]) matches Some(of) ==> (exists|
            i: usize,
        | #[trigger]
            of.inputs@.contains(i) && reads.contains(i)))
}

/// Whether some inputs are those that a line of placeholders alone may be said of.
pub(super) open spec fn has_all_of(l: Lowering, names: Seq<Text>, n: int, on: Seq<usize>) -> bool {
    forall|i: usize| #[trigger]
        on.contains(i) <==> has_each(l, names, n, i) && (some_known(l, names, n) || i
            < l.inputs@.len())
}

/// The placeholder of a name has an input, and each is one of the lowering's.
pub(super) proof fn lemma_known_had(l: Lowering, name: Text)
    requires
        all_had(l.placeholders.entries(), l.inputs@.len() as int),
    ensures
        l.placeholders.at(name) matches Some(of) ==> had_by(of, l.inputs@.len() as int),
{
    super::named::lemma_at_there(l.placeholders, name);
}

/// An input that has all of them is one of the lowering's.
pub(super) proof fn lemma_all_below(l: Lowering, names: Seq<Text>, on: Seq<usize>, i: usize)
    requires
        all_had(l.placeholders.entries(), l.inputs@.len() as int),
        has_all_of(l, names, names.len() as int, on),
        on.contains(i),
    ensures
        i < l.inputs@.len(),
{
    let n = names.len() as int;
    if some_known(l, names, n) {
        let k = choose|k: int| 0 <= k < n && l.placeholders.at(#[trigger] names[k]) is Some;
        lemma_known_had(l, names[k]);
        assert(has_each(l, names, n, i));
        assert(l.placeholders.at(names[k])->Some_0.inputs@.contains(i));
    }
}

/// Where a line of placeholders alone reads fewer than two inputs, one input has all of them.
pub(super) proof fn lemma_one_has_all(
    l: Lowering,
    names: Seq<Text>,
    on: Seq<usize>,
    reads: Set<usize>,
)
    requires
        l.inputs@.len() > 0,
        l.inputs@.len() <= usize::MAX,
        has_all_of(l, names, names.len() as int, on),
        each_read(l, names, names.len() as int, reads),
        forall|a: usize, b: usize| #[trigger]
            reads.contains(a) && #[trigger] reads.contains(b) ==> a == b,
    ensures
        on.len() > 0,
{
    let n = names.len() as int;
    let i = if some_known(l, names, n) {
        let k = choose|k: int| 0 <= k < n && l.placeholders.at(#[trigger] names[k]) is Some;
        choose|i: usize| #[trigger]
            l.placeholders.at(names[k])->Some_0.inputs@.contains(i) && reads.contains(i)
    } else {
        0
    };
    assert(has_each(l, names, n, i)) by {
        assert forall|m: int| 0 <= m < n implies (l.placeholders.at(
            #[trigger] names[m],
        ) matches Some(of) ==> of.inputs@.contains(i)) by {
            if let Some(of) = l.placeholders.at(names[m]) {
                assert(some_known(l, names, n));
                let j = choose|j: usize| #[trigger] of.inputs@.contains(j) && reads.contains(j);
                let k = choose|k: int| 0 <= k < n && l.placeholders.at(#[trigger] names[k]) is Some;
                assert(l.placeholders.at(names[k])->Some_0.inputs@.contains(i) && reads.contains(
                    i,
                ));
            }
        }
    }
    assert(on.contains(i));
}

/// Whether two lists have the same placeholders, each on the same inputs by the same conditions.
pub(super) open spec fn same_marks(
    a: Seq<(String, Placeholder)>,
    b: Seq<(String, Placeholder)>,
) -> bool {
    &&& a.len() == b.len()
    &&& forall|k: int|
        #![trigger a[k]]
        #![trigger b[k]]
        0 <= k < a.len() ==> a[k].0 == b[k].0 && a[k].1.by == b[k].1.by && (forall|i: usize|
            a[k].1.inputs@.contains(i) == b[k].1.inputs@.contains(i))
}

pub(super) proof fn lemma_same_marks(
    a: Seq<(String, Placeholder)>,
    b: Seq<(String, Placeholder)>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
)
    requires
        marks(a, sides, steps, n),
        same_marks(a, b),
    ensures
        marks(b, sides, steps, n),
{
    assert forall|k: int| 0 <= k < b.len() implies kept_well((#[trigger] b[k]).1) by {
        assert(kept_well(a[k].1));
        assert(a[k].1.inputs@.to_set() =~= b[k].1.inputs@.to_set());
    }
    assert forall|k: int, i: usize|
        0 <= k < b.len() && #[trigger] b[k].1.by@.contains_key(i) implies given_up_to(
        sides,
        steps,
        n,
        b[k].0@,
        i,
        b[k].1.by@[i],
    ) by {
        assert(a[k].1.by@.contains_key(i));
    }
    assert forall|k: int, name: Text, i: usize|
        k < n && #[trigger] gives_to(sides, steps, k, name, i) implies has_mark(b, name, i) by {
        assert(has_mark(a, name, i));
        let c = choose|c: int|
            0 <= c < a.len() && (#[trigger] a[c]).0@ == name && a[c].1.by@.contains_key(i);
        assert(b[c].0@ == name);
    }
}

/// A step that gives nothing leaves them.
pub(super) proof fn lemma_no_mark(
    all: Seq<(String, Placeholder)>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
)
    requires
        marks(all, sides, steps, n),
        0 <= n < steps.len(),
        !steps[n].gives,
    ensures
        marks(all, sides, steps, n + 1),
{
    lemma_marks_on(all, sides, steps, n);
}

proof fn lemma_marks_on(all: Seq<(String, Placeholder)>, sides: Seq<Side>, steps: Seq<Step>, n: int)
    requires
        marks(all, sides, steps, n),
    ensures
        forall|a: int, i: usize|
            0 <= a < all.len() && #[trigger] all[a].1.by@.contains_key(i) ==> given_up_to(
                sides,
                steps,
                n + 1,
                all[a].0@,
                i,
                all[a].1.by@[i],
            ),
{
    assert forall|a: int, i: usize|
        0 <= a < all.len() && #[trigger] all[a].1.by@.contains_key(i) implies given_up_to(
        sides,
        steps,
        n + 1,
        all[a].0@,
        i,
        all[a].1.by@[i],
    ) by {
        assert(given_up_to(sides, steps, n, all[a].0@, i, all[a].1.by@[i]));
        let k = choose|k: int|
            k < n && #[trigger] gives_to(sides, steps, k, all[a].0@, i) && condition_of(
                sides,
                steps,
                k,
            ) == all[a].1.by@[i];
        assert(gives_to(sides, steps, k, all[a].0@, i));
    }
}

/// A placeholder that is there, or a new one with nothing, is put behind the others.
pub(super) open spec fn has_room(
    had: Seq<(String, Placeholder)>,
    mid: Seq<(String, Placeholder)>,
    name: Text,
    a: int,
) -> bool {
    &&& 0 <= a < mid.len()
    &&& mid[a].0@ == name
    &&& ({
        ||| mid == had
        ||| 0 <= a <= had.len() && mid == had.insert(a, mid[a]) && mid[a].1.by@ == Map::<
            usize,
            usize,
        >::empty() && kept_well(mid[a].1) && forall|k: int|
            0 <= k < had.len() ==> (#[trigger] had[k]).0@ != name
    })
}

pub(super) proof fn lemma_room(
    had: Seq<(String, Placeholder)>,
    mid: Seq<(String, Placeholder)>,
    name: Text,
    a: int,
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
)
    requires
        marks(had, sides, steps, n),
        has_room(had, mid, name, a),
    ensures
        marks(mid, sides, steps, n),
{
    if mid != had {
        let back = |k: int|
            if k < a {
                k
            } else {
                k - 1
            };
        assert forall|k: int| 0 <= k < mid.len() && k != a implies #[trigger] mid[k] == had[back(
            k,
        )] by {}
        assert forall|b: int, c: int| 0 <= b < c < mid.len() implies (#[trigger] mid[b]).0@ != (
        #[trigger] mid[c]).0@ by {
            if b != a && c != a {
                assert(mid[b] == had[back(b)] && mid[c] == had[back(c)]);
            } else if b == a {
                assert(mid[c] == had[back(c)]);
            } else {
                assert(mid[b] == had[back(b)]);
            }
        }
        assert forall|k: int| 0 <= k < mid.len() implies kept_well((#[trigger] mid[k]).1) by {
            if k != a {
                assert(mid[k] == had[back(k)]);
            }
        }
        assert forall|k: int, i: usize|
            0 <= k < mid.len() && #[trigger] mid[k].1.by@.contains_key(i) implies given_up_to(
            sides,
            steps,
            n,
            mid[k].0@,
            i,
            mid[k].1.by@[i],
        ) by {
            assert(k != a);
            assert(had[back(k)].1.by@.contains_key(i));
        }
        assert forall|k: int, of: Text, i: usize|
            k < n && #[trigger] gives_to(sides, steps, k, of, i) implies has_mark(mid, of, i) by {
            assert(has_mark(had, of, i));
            let c = choose|c: int|
                0 <= c < had.len() && (#[trigger] had[c]).0@ == of && had[c].1.by@.contains_key(i);
            let d = if c < a {
                c
            } else {
                c + 1
            };
            assert(mid[d] == had[c]);
        }
    }
}

/// One step more that gives a placeholder, to one that is there.
pub(super) proof fn lemma_one_mark(
    had: Seq<(String, Placeholder)>,
    now: Seq<(String, Placeholder)>,
    a: int,
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
)
    requires
        marks(had, sides, steps, n),
        0 <= n < steps.len(),
        0 <= a < had.len(),
        gives_to(sides, steps, n, had[a].0@, steps[n].input),
        now == had.update(a, now[a]),
        now[a].0 == had[a].0,
        kept_well(now[a].1),
        now[a].1.by@ == had[a].1.by@.insert(steps[n].input, condition_of(sides, steps, n)),
    ensures
        marks(now, sides, steps, n + 1),
{
    lemma_marks_on(had, sides, steps, n);
    let input = steps[n].input;
    assert forall|b: int, c: int| 0 <= b < c < now.len() implies (#[trigger] now[b]).0@ != (
    #[trigger] now[c]).0@ by {
        assert(had[b].0@ != had[c].0@);
        assert(now[b].0 == had[b].0 && now[c].0 == had[c].0);
    }
    assert forall|k: int| 0 <= k < now.len() implies kept_well((#[trigger] now[k]).1) by {
        if k != a {
            assert(now[k] == had[k]);
        }
    }
    assert forall|k: int, i: usize|
        0 <= k < now.len() && #[trigger] now[k].1.by@.contains_key(i) implies given_up_to(
        sides,
        steps,
        n + 1,
        now[k].0@,
        i,
        now[k].1.by@[i],
    ) by {
        if k == a && i == input {
            assert(gives_to(sides, steps, n, now[k].0@, i));
        } else {
            assert(had[k].1.by@.contains_key(i));
            assert(now[k].0 == had[k].0);
        }
    }
    assert forall|k: int, name: Text, i: usize|
        k < n + 1 && #[trigger] gives_to(sides, steps, k, name, i) implies has_mark(
        now,
        name,
        i,
    ) by {
        if k == n {
            assert(now[a].0@ == name);
        } else {
            assert(has_mark(had, name, i));
            let c = choose|c: int|
                0 <= c < had.len() && (#[trigger] had[c]).0@ == name && had[c].1.by@.contains_key(
                    i,
                );
            assert(now[c].0@ == name && now[c].1.by@.contains_key(i));
        }
    }
}

// ---- What the steps write
/// Whether a step writes the column of a placeholder on an input.
pub(super) open spec fn column_on(steps: Seq<Step>, i: int) -> spec_fn(int) -> bool {
    |k: int| steps[k].input == i && steps[k].gives
}

/// Whether a step is a filter of an input.
pub(super) open spec fn test_on(steps: Seq<Step>, i: int) -> spec_fn(int) -> bool {
    |k: int| steps[k].input == i && !steps[k].gives
}

/// The steps that wrote each column and each filter, by input.
pub(super) ghost struct Writing {
    pub(super) bound: Seq<Seq<int>>,
    pub(super) filters: Seq<Seq<int>>,
    /// The lines of `condition`, by which the events that may be absent are found.
    pub(super) said: Seq<Line>,
}

/// Whether the first `n` steps have written a column each on their input, or a filter, and nothing
/// else was written.
pub(super) open spec fn writes(
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
    had: Events,
    now: Events,
    by: Writing,
) -> bool {
    &&& now.pairs == had.pairs && now.wheres == had.wheres
    &&& now.bound@.len() == had.bound@.len() && by.bound.len() == had.bound@.len()
    &&& now.filters@.len() == had.filters@.len() && by.filters.len() == had.filters@.len()
    &&& forall|i: int|
        #![trigger by.bound[i]]
        #![trigger now.bound@[i]]
        0 <= i < by.bound.len() ==> just_those(by.bound[i], n, column_on(steps, i))
            && now.bound@[i]@.len() == had.bound@[i]@.len() + by.bound[i].len()
            && had.bound@[i]@.is_prefix_of(now.bound@[i]@)
    &&& forall|i: int, g: int|
        #![trigger by.bound[i][g]]
        0 <= i < by.bound.len() && 0 <= g < by.bound[i].len()
            ==> now.bound@[i]@[had.bound@[i]@.len() + g].0@ == "$ph."@
            + sides[steps[by.bound[i][g]].side as int].name@
    &&& forall|i: int|
        #![trigger by.filters[i]]
        #![trigger now.filters@[i]]
        0 <= i < by.filters.len() ==> just_those(by.filters[i], n, test_on(steps, i))
            && now.filters@[i]@.len() == had.filters@[i]@.len() + by.filters[i].len()
            && had.filters@[i]@.is_prefix_of(now.filters@[i]@)
}

/// Whether the sides of the steps and their lines are of kinds that are proved.
pub(super) open spec fn steps_covered(
    l: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
) -> bool {
    &&& proved_in(l)
    &&& forall|k: int|
        0 <= k < steps.len() ==> covered(*sides[(#[trigger] steps[k]).side as int].other, 0)
            && covered_truth(*lines[condition_of(sides, steps, k) as int], 0)
}

/// Whether each column that was written is worth the other side of its line, and each filter holds
/// where its line does, on a row of the input alone.
pub(super) open spec fn writes_told(
    was: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    had: Events,
    now: Events,
    by: Writing,
) -> bool {
    &&& grows(was, is)
    &&& forall|i: int, g: int|
        #![trigger by.bound[i][g]]
        0 <= i < by.bound.len() && 0 <= g < by.bound[i].len() ==> gives_value(
            was,
            is,
            now.bound@[i]@[had.bound@[i]@.len() + g].1,
            *sides[steps[by.bound[i][g]].side as int].other,
            Ctx::Below(i as usize),
            0,
        )
    &&& forall|i: int, g: int|
        #![trigger by.filters[i][g]]
        0 <= i < by.filters.len() && 0 <= g < by.filters[i].len() ==> gives_truth(
            was,
            is,
            now.filters@[i]@[had.filters@[i]@.len() + g],
            *lines[condition_of(sides, steps, by.filters[i][g]) as int],
            Ctx::Below(i as usize),
            0,
        )
}

/// No step has written anything.
pub(super) proof fn lemma_none_written(
    was: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    had: Events,
) -> (by: Writing)
    requires
        grows(was, was),
    ensures
        writes(sides, steps, 0, had, had, by),
        writes_told(was, was, lines, sides, steps, had, had, by),
{
    let by = Writing {
        bound: Seq::new(had.bound@.len(), |i: int| Seq::empty()),
        filters: Seq::new(had.filters@.len(), |i: int| Seq::empty()),
        said: Seq::empty(),
    };
    assert forall|i: int| 0 <= i < by.bound.len() implies just_those(
        #[trigger] by.bound[i],
        0,
        column_on(steps, i),
    ) by {}
    assert forall|i: int| 0 <= i < by.filters.len() implies just_those(
        #[trigger] by.filters[i],
        0,
        test_on(steps, i),
    ) by {}
    by
}

/// One step more writes a column.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_column(
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
    had: Events,
    now: Events,
    then: Events,
    a: Writing,
) -> (b: Writing)
    requires
        writes(sides, steps, n, had, now, a),
        0 <= n < steps.len(),
        steps[n].gives,
        steps[n].input < now.bound@.len(),
        then == (Events { bound: then.bound, ..now }),
        then.bound@ == now.bound@.update(steps[n].input as int, then.bound@[steps[n].input as int]),
        then.bound@[steps[n].input as int]@ == now.bound@[steps[n].input as int]@.push(
            then.bound@[steps[n].input as int]@.last(),
        ),
        then.bound@[steps[n].input as int]@.last().0@ == "$ph."@
            + sides[steps[n].side as int].name@,
    ensures
        writes(sides, steps, n + 1, had, then, b),
        b.filters == a.filters,
        b.bound == a.bound.update(steps[n].input as int, a.bound[steps[n].input as int].push(n)),
{
    let at = steps[n].input as int;
    let b = Writing { bound: a.bound.update(at, a.bound[at].push(n)), ..a };
    assert forall|i: int|
        #![trigger b.bound[i]]
        #![trigger then.bound@[i]]
        0 <= i < b.bound.len() implies just_those(b.bound[i], n + 1, column_on(steps, i))
        && then.bound@[i]@.len() == had.bound@[i]@.len() + b.bound[i].len()
        && had.bound@[i]@.is_prefix_of(then.bound@[i]@) by {
        assert(just_those(a.bound[i], n, column_on(steps, i)));
        if i == at {
            lemma_some_more(a.bound[i], b.bound[i], n, column_on(steps, i), column_on(steps, i));
        } else {
            lemma_none_more(a.bound[i], n, column_on(steps, i), column_on(steps, i));
        }
    }
    assert forall|i: int, g: int|
        #![trigger b.bound[i][g]]
        0 <= i < b.bound.len() && 0 <= g
            < b.bound[i].len() implies then.bound@[i]@[had.bound@[i]@.len() + g].0@ == "$ph."@
        + sides[steps[b.bound[i][g]].side as int].name@ by {
        assert(now.bound@[i]@.len() == had.bound@[i]@.len() + a.bound[i].len());
        if g < a.bound[i].len() {
            assert(b.bound[i][g] == a.bound[i][g]);
        }
    }
    assert forall|i: int|
        #![trigger b.filters[i]]
        #![trigger then.filters@[i]]
        0 <= i < b.filters.len() implies just_those(b.filters[i], n + 1, test_on(steps, i))
        && then.filters@[i]@.len() == had.filters@[i]@.len() + b.filters[i].len()
        && had.filters@[i]@.is_prefix_of(then.filters@[i]@) by {
        assert(just_those(a.filters[i], n, test_on(steps, i)));
        lemma_none_more(a.filters[i], n, test_on(steps, i), test_on(steps, i));
    }
    b
}

/// One step more writes a filter.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_test(
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
    had: Events,
    now: Events,
    then: Events,
    a: Writing,
) -> (b: Writing)
    requires
        writes(sides, steps, n, had, now, a),
        0 <= n < steps.len(),
        !steps[n].gives,
        steps[n].input < now.filters@.len(),
        then == (Events { filters: then.filters, ..now }),
        then.filters@ == now.filters@.update(
            steps[n].input as int,
            then.filters@[steps[n].input as int],
        ),
        then.filters@[steps[n].input as int]@ == now.filters@[steps[n].input as int]@.push(
            then.filters@[steps[n].input as int]@.last(),
        ),
    ensures
        writes(sides, steps, n + 1, had, then, b),
        b.bound == a.bound,
        b.filters == a.filters.update(
            steps[n].input as int,
            a.filters[steps[n].input as int].push(n),
        ),
{
    let at = steps[n].input as int;
    let b = Writing { filters: a.filters.update(at, a.filters[at].push(n)), ..a };
    assert forall|i: int|
        #![trigger b.filters[i]]
        #![trigger then.filters@[i]]
        0 <= i < b.filters.len() implies just_those(b.filters[i], n + 1, test_on(steps, i))
        && then.filters@[i]@.len() == had.filters@[i]@.len() + b.filters[i].len()
        && had.filters@[i]@.is_prefix_of(then.filters@[i]@) by {
        assert(just_those(a.filters[i], n, test_on(steps, i)));
        if i == at {
            lemma_some_more(a.filters[i], b.filters[i], n, test_on(steps, i), test_on(steps, i));
        } else {
            lemma_none_more(a.filters[i], n, test_on(steps, i), test_on(steps, i));
        }
    }
    assert forall|i: int|
        #![trigger b.bound[i]]
        #![trigger then.bound@[i]]
        0 <= i < b.bound.len() implies just_those(b.bound[i], n + 1, column_on(steps, i))
        && then.bound@[i]@.len() == had.bound@[i]@.len() + b.bound[i].len()
        && had.bound@[i]@.is_prefix_of(then.bound@[i]@) by {
        assert(just_those(a.bound[i], n, column_on(steps, i)));
        lemma_none_more(a.bound[i], n, column_on(steps, i), column_on(steps, i));
    }
    assert forall|i: int, g: int|
        #![trigger b.bound[i][g]]
        0 <= i < b.bound.len() && 0 <= g
            < b.bound[i].len() implies then.bound@[i]@[had.bound@[i]@.len() + g].0@ == "$ph."@
        + sides[steps[b.bound[i][g]].side as int].name@ by {
        assert(a.bound[i][g] == b.bound[i][g]);
    }
    b
}

/// What was written says the same in a lowering that has grown.
#[verifier::spinoff_prover]
proof fn lemma_written_later(
    was: Lowering,
    to: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    had: Events,
    now: Events,
    by: Writing,
)
    requires
        proved_in(was),
        grows(was, was),
        writes_told(was, to, lines, sides, steps, had, now, by),
        grows(to, is),
    ensures
        writes_told(was, is, lines, sides, steps, had, now, by),
{
    super::boxes::lemma_grows_on(was, to, is);
    assert forall|i: int, g: int|
        #![trigger by.bound[i][g]]
        0 <= i < by.bound.len() && 0 <= g < by.bound[i].len() implies gives_value(
        was,
        is,
        now.bound@[i]@[had.bound@[i]@.len() + g].1,
        *sides[steps[by.bound[i][g]].side as int].other,
        Ctx::Below(i as usize),
        0,
    ) by {
        let t = now.bound@[i]@[had.bound@[i]@.len() + g].1;
        lemma_value_later(
            was,
            was,
            to,
            is,
            t,
            t,
            *sides[steps[by.bound[i][g]].side as int].other,
            Ctx::Below(i as usize),
        );
    }
    assert forall|i: int, g: int|
        #![trigger by.filters[i][g]]
        0 <= i < by.filters.len() && 0 <= g < by.filters[i].len() implies gives_truth(
        was,
        is,
        now.filters@[i]@[had.filters@[i]@.len() + g],
        *lines[condition_of(sides, steps, by.filters[i][g]) as int],
        Ctx::Below(i as usize),
        0,
    ) by {
        let t = now.filters@[i]@[had.filters@[i]@.len() + g];
        lemma_truth_later(
            was,
            was,
            to,
            is,
            t,
            t,
            *lines[condition_of(sides, steps, by.filters[i][g]) as int],
            Ctx::Below(i as usize),
        );
    }
}

/// A column more that is worth the other side of its line.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_column_told(
    was: Lowering,
    from: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
    had: Events,
    now: Events,
    then: Events,
    a: Writing,
    b: Writing,
)
    requires
        proved_in(was),
        proved_in(from),
        grows(was, was),
        grows(is, is),
        writes(sides, steps, n, had, now, a),
        writes_told(was, from, lines, sides, steps, had, now, a),
        0 <= n < steps.len(),
        steps[n].input < now.bound@.len(),
        then.filters == now.filters,
        then.bound@ == now.bound@.update(steps[n].input as int, then.bound@[steps[n].input as int]),
        then.bound@[steps[n].input as int]@ == now.bound@[steps[n].input as int]@.push(
            then.bound@[steps[n].input as int]@.last(),
        ),
        gives_value(
            from,
            is,
            then.bound@[steps[n].input as int]@.last().1,
            *sides[steps[n].side as int].other,
            Ctx::Below(steps[n].input),
            0,
        ),
        b.filters == a.filters,
        b.bound == a.bound.update(steps[n].input as int, a.bound[steps[n].input as int].push(n)),
    ensures
        writes_told(was, is, lines, sides, steps, had, then, b),
{
    lemma_written_later(was, from, is, lines, sides, steps, had, now, a);
    let at = steps[n].input as int;
    let t = then.bound@[at]@.last().1;
    lemma_value_later(
        was,
        from,
        is,
        is,
        t,
        t,
        *sides[steps[n].side as int].other,
        Ctx::Below(steps[n].input),
    );
    assert forall|i: int, g: int|
        #![trigger b.bound[i][g]]
        0 <= i < b.bound.len() && 0 <= g < b.bound[i].len() implies gives_value(
        was,
        is,
        then.bound@[i]@[had.bound@[i]@.len() + g].1,
        *sides[steps[b.bound[i][g]].side as int].other,
        Ctx::Below(i as usize),
        0,
    ) by {
        assert(now.bound@[i]@.len() == had.bound@[i]@.len() + a.bound[i].len());
        if g < a.bound[i].len() {
            assert(b.bound[i][g] == a.bound[i][g]);
        }
    }
    assert forall|i: int, g: int|
        #![trigger b.filters[i][g]]
        0 <= i < b.filters.len() && 0 <= g < b.filters[i].len() implies gives_truth(
        was,
        is,
        then.filters@[i]@[had.filters@[i]@.len() + g],
        *lines[condition_of(sides, steps, b.filters[i][g]) as int],
        Ctx::Below(i as usize),
        0,
    ) by {
        assert(b.filters[i][g] == a.filters[i][g]);
    }
}

/// A filter more that holds where its line does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_test_told(
    was: Lowering,
    from: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    n: int,
    had: Events,
    now: Events,
    then: Events,
    a: Writing,
    b: Writing,
)
    requires
        proved_in(was),
        proved_in(from),
        grows(was, was),
        grows(is, is),
        writes(sides, steps, n, had, now, a),
        writes_told(was, from, lines, sides, steps, had, now, a),
        0 <= n < steps.len(),
        steps[n].input < now.filters@.len(),
        then.bound == now.bound,
        then.filters@ == now.filters@.update(
            steps[n].input as int,
            then.filters@[steps[n].input as int],
        ),
        then.filters@[steps[n].input as int]@ == now.filters@[steps[n].input as int]@.push(
            then.filters@[steps[n].input as int]@.last(),
        ),
        gives_truth(
            from,
            is,
            then.filters@[steps[n].input as int]@.last(),
            *lines[condition_of(sides, steps, n) as int],
            Ctx::Below(steps[n].input),
            0,
        ),
        b.bound == a.bound,
        b.filters == a.filters.update(
            steps[n].input as int,
            a.filters[steps[n].input as int].push(n),
        ),
    ensures
        writes_told(was, is, lines, sides, steps, had, then, b),
{
    lemma_written_later(was, from, is, lines, sides, steps, had, now, a);
    let at = steps[n].input as int;
    let t = then.filters@[at]@.last();
    lemma_truth_later(
        was,
        from,
        is,
        is,
        t,
        t,
        *lines[condition_of(sides, steps, n) as int],
        Ctx::Below(steps[n].input),
    );
    assert forall|i: int, g: int|
        #![trigger b.filters[i][g]]
        0 <= i < b.filters.len() && 0 <= g < b.filters[i].len() implies gives_truth(
        was,
        is,
        then.filters@[i]@[had.filters@[i]@.len() + g],
        *lines[condition_of(sides, steps, b.filters[i][g]) as int],
        Ctx::Below(i as usize),
        0,
    ) by {
        assert(now.filters@[i]@.len() == had.filters@[i]@.len() + a.filters[i].len());
        if g < a.filters[i].len() {
            assert(b.filters[i][g] == a.filters[i][g]);
        }
    }
    assert forall|i: int, g: int|
        #![trigger b.bound[i][g]]
        0 <= i < b.bound.len() && 0 <= g < b.bound[i].len() implies gives_value(
        was,
        is,
        then.bound@[i]@[had.bound@[i]@.len() + g].1,
        *sides[steps[b.bound[i][g]].side as int].other,
        Ctx::Below(i as usize),
        0,
    ) by {
        assert(b.bound[i][g] == a.bound[i][g]);
    }
}

// ---- All of it
/// What `Lowering::definitions` has made of the lines: `mid` is the lowering with the
/// placeholders, before the columns and the filters are written. Its placeholders are those of `is`
/// where the steps are covered ([`writes_told`]), and nothing says so elsewhere.
pub(super) open spec fn defined_by(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
) -> bool {
    &&& lines.len() <= usize::MAX
    &&& mid == (Lowering { placeholders: mid.placeholders, optional: mid.optional, ..was })
    &&& forall|n: int| 0 <= n < sides.len() ==> side_right(was, lines, #[trigger] sides[n])
    &&& has_sides(was, lines, sides, lines.len() as int)
    &&& are_steps(sides, steps, was.inputs@.len() as int)
    &&& was.placeholders.entries().len() == 0 ==> marks(
        mid.placeholders.entries(),
        sides,
        steps,
        steps.len() as int,
    ) && all_had(mid.placeholders.entries(), was.inputs@.len() as int)
    &&& absent_found(mid, by.said)
    &&& was.placeholders.entries().len() == 0 ==> zeros_known(mid, sides)
    &&& writes(sides, steps, steps.len() as int, had, now, by)
    &&& steps_covered(mid, lines, sides, steps) ==> writes_told(
        mid,
        is,
        lines,
        sides,
        steps,
        had,
        now,
        by,
    )
}

/// Whether the inputs that may have no event are those that lines of `condition` say so of.
pub(super) open spec fn absent_found(l: Lowering, said: Seq<Line>) -> bool {
    &&& btree_set_inv(&l.optional)
    &&& forall|i: usize| #[trigger]
        l.optional@.contains(i) <==> i < l.inputs@.len() && lacks(l, said, i)
}

/// What was marked as in a second list, and that as in a third.
pub(super) proof fn lemma_marks_over(
    a: Seq<(String, Placeholder)>,
    b: Seq<(String, Placeholder)>,
    c: Seq<(String, Placeholder)>,
)
    requires
        same_marks(a, b),
        same_marks(b, c),
    ensures
        same_marks(a, c),
{
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] a[k].0 == c[k].0 && a[k].1.by
        == c[k].1.by && (forall|i: usize|
        a[k].1.inputs@.contains(i) == c[k].1.inputs@.contains(i)) by {
        assert(b[k].0 == a[k].0);
    }
}

/// The inputs that were found to lack an event are still those, in a lowering whose placeholders
/// have the same inputs.
pub(super) proof fn lemma_absent_kept(was: Lowering, is: Lowering, said: Seq<Line>)
    requires
        is == (Lowering { placeholders: is.placeholders, optional: is.optional, ..was }),
        same_marks(was.placeholders.entries(), is.placeholders.entries()),
        btree_set_inv(&is.optional),
        forall|i: usize| #[trigger]
            is.optional@.contains(i) <==> i < was.inputs@.len() && lacks(was, said, i),
    ensures
        absent_found(is, said),
{
    let (a, b) = (was.placeholders, is.placeholders);
    assert forall|k: int| 0 <= k < a.entries().len() implies (#[trigger] a.entries()[k]).0
        == b.entries()[k].0 by {}
    assert forall|i: usize| lacks(was, said, i) == #[trigger] lacks(is, said, i) by {
        assert forall|name: Text| #[trigger] stands_on(was, name, i) == stands_on(is, name, i) by {
            lemma_same_at(a, b, name);
            assert(counted_input(was, name) == counted_input(is, name));
        }
        lemma_lacks_alike(was, is, said, i);
    }
}

/// Whether there are such sides and steps, with the lines of `condition`.
pub(super) open spec fn definitions_told(
    was: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    said: Seq<Line>,
    had: Events,
    now: Events,
) -> bool {
    exists|mid: Lowering, sides: Seq<Side>, steps: Seq<Step>, by: Writing| #[trigger]
        defined_by(was, mid, is, lines, had, now, sides, steps, by) && by.said == said
}

/// Each line `$x = $e.field` is on the input of `$e`, which has `$x`: by this line, or it is a
/// filter there. And what an input has of a placeholder is a column of its own.
pub(super) proof fn lemma_line_marked(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
    c: usize,
    name: Text,
    input: usize,
) -> (a: int)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        was.placeholders.entries().len() == 0,
        had.filters@.len() == was.inputs@.len(),
        c < lines.len(),
        gives_field(was, *lines[c as int], name, input),
    ensures
        0 <= a < mid.placeholders.entries().len(),
        mid.placeholders.entries()[a].0@ == name,
        mid.placeholders.entries()[a].1.by@.contains_key(input),
        mid.placeholders.entries()[a].1.by@[input] == c || exists|g: int|
            0 <= g < by.filters[input as int].len() && condition_of(
                sides,
                steps,
                #[trigger] by.filters[input as int][g],
            ) == c,
{
    let all = mid.placeholders.entries();
    lemma_line_said(was, lines, sides, steps, c, name, input);
    let k = choose|k: int|
        0 <= k < steps.len() && (#[trigger] steps[k]).input == input
            && sides[steps[k].side as int].condition == c;
    assert(step_right(sides, steps.take(k), steps[k]));
    let side = sides[steps[k].side as int];
    lemma_side_name(was, lines, side, c, name, input);
    assert(is_held(sides, steps, name, input));
    let j = lemma_giver(sides, steps, name, input);
    assert(step_right(sides, steps.take(j), steps[j]));
    assert(gives_to(sides, steps, j, name, input));
    assert(has_mark(all, name, input));
    let a = choose|a: int|
        0 <= a < all.len() && (#[trigger] all[a]).0@ == name && all[a].1.by@.contains_key(input);
    assert(given_up_to(sides, steps, steps.len() as int, name, input, all[a].1.by@[input]));
    let m = choose|m: int|
        m < steps.len() && #[trigger] gives_to(sides, steps, m, name, input) && condition_of(
            sides,
            steps,
            m,
        ) == all[a].1.by@[input];
    assert(m == j);
    if k != j {
        assert(!steps[k].gives);
        assert(just_those(
            by.filters[input as int],
            steps.len() as int,
            test_on(steps, input as int),
        ));
        assert(test_on(steps, input as int)(k));
        let g = choose|g: int|
            0 <= g < by.filters[input as int].len() && by.filters[input as int][g] == k;
        assert(condition_of(sides, steps, by.filters[input as int][g]) == c);
    }
    a
}

/// A line that assigns a placeholder from a field is a side about no other.
proof fn lemma_side_name(
    l: Lowering,
    lines: Seq<&Part>,
    side: Side,
    c: usize,
    name: Text,
    input: usize,
)
    requires
        side_right(l, lines, side),
        side.condition == c,
        gives_field(l, *lines[c as int], name, input),
    ensures
        side.name@ == name,
{
}

} // verus!
