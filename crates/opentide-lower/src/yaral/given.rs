//! Which line of `events` gives which variable to which event, before anything is made of it.
//!
//! What is proved ([`are_steps`]): `Lowering::sides` reads each line `$x = $e.field`, either way
//! round, as one that may give `$x` to the input of `$e`; and [`steps_of`] makes a list in which a
//! line is said of an input once, only of the input whose fields it reads, and, where it reads no
//! variable, of that input for certain, so no such line is left out. Of the lines about one
//! variable on one input the first of the list gives it, and each after it is a test of the
//! value that is there ([`lemma_giver`]). So the lines that `Lowering::definitions` says it used are
//! equalities with a variable for a side, and each `$x = $e.field` is among them ([`used_told`]).
//!
//! What `Lowering::definitions` makes of the list is in `yaral::marked`.
//!
//! Not proved: that the loop ends. Of a line
//! that reads variables (`$y = strings.concat($x, "a")`) only that it is said of an input that has
//! them is asked by the code, and not said here.

use std::collections::BTreeSet;

use opentide_yaral::reading::{Kind, Part, Sign};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_set_inv, btree_set_wf};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use super::Lowering;
use super::expr::is_literal;
#[cfg(verus_keep_ghost)]
use super::fields::Input;
#[cfg(verus_keep_ghost)]
use super::fits::{input_from, input_of};
use super::named::{Named, Names};
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{pointed, preorder};
use super::query::{bare_variable, placeholder_names};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

/// A condition read as the definition of a variable: `$name = other`.
#[verus_verify]
pub(super) struct Side<'p> {
    /// The place of the condition in the list.
    pub(super) condition: usize,
    pub(super) name: String,
    pub(super) other: &'p Part,
    /// The variables that `other` reads.
    pub(super) by: Vec<String>,
    /// The inputs whose fields `other` reads.
    pub(super) fields: BTreeSet<usize>,
}

/// What a condition that defines a variable is on one input.
#[verus_verify]
pub(super) struct Step {
    pub(super) side: usize,
    pub(super) input: usize,
    /// Whether it gives the variable there. Else the input has the variable
    /// already, and this is a test of it.
    pub(super) gives: bool,
}

verus! {

/// The variable that a part is.
pub(super) open spec fn name_of(part: Part) -> Text {
    match part.is {
        Kind::Variable(name) => name@,
        _ => Seq::empty(),
    }
}

/// The event variable of the field that a part is.
pub(super) open spec fn of_field(part: Part) -> Text {
    match part.is {
        Kind::Field(path) => path.of@,
        _ => Seq::empty(),
    }
}

/// Whether a part reads a field or a column of an input itself.
pub(super) open spec fn reads_input(l: Lowering, part: Part, input: usize) -> bool {
    match part.is {
        Kind::Field(path) => input_of(l, path.of@) == Some(input as int),
        Kind::Column(table, _) => input_of(l, "%"@ + table@) == Some(input as int),
        _ => false,
    }
}

/// Whether some part of a list does.
pub(super) open spec fn some_reads(l: Lowering, parts: Seq<Part>, input: usize) -> bool {
    exists|k: int| 0 <= k < parts.len() && reads_input(l, #[trigger] parts[k], input)
}

/// Whether a line is an equality of a variable and another part.
pub(super) open spec fn says_side(line: Part, name: Text, other: Part) -> bool {
    line.is matches Kind::Compare(a, sign, b, nocase) && sign is Eq && !nocase && ({
        ||| a.is matches Kind::Variable(x) && x@ == name && *b == other
        ||| b.is matches Kind::Variable(x) && x@ == name && *a == other
    })
}

/// Whether what a line may define was read of it.
pub(super) open spec fn side_right(l: Lowering, lines: Seq<&Part>, side: Side) -> bool {
    &&& side.condition < lines.len()
    &&& says_side(*lines[side.condition as int], side.name@, *side.other)
    &&& !l.outcomes.has(side.name@)
    &&& btree_set_inv(&side.fields)
    &&& forall|i: usize| #[trigger]
        side.fields@.contains(i) <==> some_reads(l, preorder(*side.other), i)
}

/// Whether the inputs of some sides are all below a number.
pub(super) open spec fn sides_put(sides: Seq<Side>, inputs: int) -> bool {
    forall|n: int|
        0 <= n < sides.len() ==> btree_set_inv(&(#[trigger] sides[n]).fields) && forall|i: usize|
         #[trigger]
            sides[n].fields@.contains(i) ==> i < inputs
}

/// Whether a line assigns a variable from one field of an input, and may.
pub(super) open spec fn gives_field(l: Lowering, line: Part, name: Text, input: usize) -> bool {
    &&& exists|other: Part| #[trigger]
        says_side(line, name, other) && (other.is matches Kind::Field(path) && input_of(l, path.of@)
            == Some(input as int))
    &&& input_of(l, name) is None
    &&& !l.outcomes.has(name)
}

/// Whether a side reads the fields of one input and no variable.
pub(super) open spec fn is_ready(side: Side, input: usize) -> bool {
    &&& side.by@.len() == 0
    &&& side.fields@.contains(input)
    &&& forall|i: usize| #[trigger] side.fields@.contains(i) ==> i == input
}

/// Whether each line that assigns a variable from one field is a side.
pub(super) open spec fn has_sides(
    l: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    n: int,
) -> bool {
    forall|c: int, name: Text, input: usize|
        0 <= c < n && #[trigger] gives_field(l, *lines[c], name, input) ==> exists|k: int|
            0 <= k < sides.len() && (#[trigger] sides[k]).condition == c && sides[k].name@ == name
                && is_ready(sides[k], input)
}

/// Whether a step says a condition of an input.
pub(super) open spec fn is_said(
    sides: Seq<Side>,
    steps: Seq<Step>,
    c: usize,
    input: usize,
) -> bool {
    exists|k: int|
        0 <= k < steps.len() && (#[trigger] steps[k]).input == input
            && sides[steps[k].side as int].condition == c
}

/// Whether a step is about a variable on an input.
pub(super) open spec fn is_held(
    sides: Seq<Side>,
    steps: Seq<Step>,
    name: Text,
    input: usize,
) -> bool {
    exists|k: int|
        0 <= k < steps.len() && (#[trigger] steps[k]).input == input
            && sides[steps[k].side as int].name@ == name
}

/// Whether a step is right beside those before it: it says of an input a condition that was not
/// said of it and that reads the fields of no other input, and gives the variable just where no
/// step before does.
pub(super) open spec fn step_right(sides: Seq<Side>, before: Seq<Step>, step: Step) -> bool {
    &&& step.side < sides.len()
    &&& forall|i: usize| #[trigger] sides[step.side as int].fields@.contains(i) ==> i == step.input
    &&& !is_said(sides, before, sides[step.side as int].condition, step.input)
    &&& step.gives == !is_held(sides, before, sides[step.side as int].name@, step.input)
}

/// Whether each step is.
pub(super) open spec fn steps_right(sides: Seq<Side>, steps: Seq<Step>) -> bool {
    forall|k: int| 0 <= k < steps.len() ==> step_right(sides, steps.take(k), #[trigger] steps[k])
}

/// Whether the steps are those of the sides: each is right, and a side that reads the fields of
/// one input and no variable has its condition said of that input.
pub(super) open spec fn are_steps(sides: Seq<Side>, steps: Seq<Step>, inputs: int) -> bool {
    &&& steps_right(sides, steps)
    &&& forall|k: int| 0 <= k < steps.len() ==> (#[trigger] steps[k]).input < inputs
    &&& forall|n: int, i: usize|
        0 <= n < sides.len() && #[trigger] is_ready(sides[n], i) ==> is_said(
            sides,
            steps,
            sides[n].condition,
            i,
        )
}

/// One step more.
proof fn lemma_step_more(sides: Seq<Side>, steps: Seq<Step>, step: Step)
    requires
        steps_right(sides, steps),
        step_right(sides, steps, step),
    ensures
        steps_right(sides, steps.push(step)),
        forall|c: usize, i: usize| #[trigger]
            is_said(sides, steps.push(step), c, i) == (is_said(sides, steps, c, i) || (i
                == step.input && sides[step.side as int].condition == c)),
        forall|name: Text, i: usize| #[trigger]
            is_held(sides, steps.push(step), name, i) == (is_held(sides, steps, name, i) || (i
                == step.input && sides[step.side as int].name@ == name)),
{
    let more = steps.push(step);
    assert forall|k: int| 0 <= k < more.len() implies step_right(
        sides,
        more.take(k),
        #[trigger] more[k],
    ) by {
        if k < steps.len() {
            assert(more.take(k) =~= steps.take(k));
            assert(more[k] == steps[k]);
        } else {
            assert(more.take(k) =~= steps);
        }
    }
    assert(more[steps.len() as int] == step);
    assert forall|c: usize, i: usize| is_said(sides, steps, c, i) implies #[trigger] is_said(
        sides,
        more,
        c,
        i,
    ) by {
        let k = choose|k: int|
            0 <= k < steps.len() && (#[trigger] steps[k]).input == i
                && sides[steps[k].side as int].condition == c;
        assert(more[k] == steps[k]);
    }
    assert forall|c: usize, i: usize| #[trigger]
        is_said(sides, more, c, i) && !(i == step.input && sides[step.side as int].condition
            == c) implies is_said(sides, steps, c, i) by {
        let k = choose|k: int|
            0 <= k < more.len() && (#[trigger] more[k]).input == i
                && sides[more[k].side as int].condition == c;
        assert(more[k] == steps[k]);
    }
    assert forall|name: Text, i: usize| is_held(sides, steps, name, i) implies #[trigger] is_held(
        sides,
        more,
        name,
        i,
    ) by {
        let k = choose|k: int|
            0 <= k < steps.len() && (#[trigger] steps[k]).input == i
                && sides[steps[k].side as int].name@ == name;
        assert(more[k] == steps[k]);
    }
    assert forall|name: Text, i: usize| #[trigger]
        is_held(sides, more, name, i) && !(i == step.input && sides[step.side as int].name@
            == name) implies is_held(sides, steps, name, i) by {
        let k = choose|k: int|
            0 <= k < more.len() && (#[trigger] more[k]).input == i
                && sides[more[k].side as int].name@ == name;
        assert(more[k] == steps[k]);
    }
}

/// A variable that some step is about on an input is given to it by one step, before each
/// other about it.
pub(super) proof fn lemma_giver(sides: Seq<Side>, steps: Seq<Step>, name: Text, input: usize) -> (k:
    int)
    requires
        steps_right(sides, steps),
        is_held(sides, steps, name, input),
    ensures
        0 <= k < steps.len(),
        steps[k].gives && steps[k].input == input && sides[steps[k].side as int].name@ == name,
        forall|m: int|
            0 <= m < steps.len() && m != k && (#[trigger] steps[m]).input == input
                && sides[steps[m].side as int].name@ == name ==> k < m && !steps[m].gives,
    decreases steps.len(),
{
    let less = steps.drop_last();
    let n = steps.len() - 1;
    assert(less =~= steps.take(n));
    assert(step_right(sides, steps.take(n), steps[n]));
    assert forall|k: int| 0 <= k < less.len() implies step_right(
        sides,
        less.take(k),
        #[trigger] less[k],
    ) by {
        assert(less.take(k) =~= steps.take(k));
        assert(less[k] == steps[k]);
    }
    if is_held(sides, less, name, input) {
        let k = lemma_giver(sides, less, name, input);
        assert forall|m: int|
            0 <= m < steps.len() && m != k && (#[trigger] steps[m]).input == input
                && sides[steps[m].side as int].name@ == name implies k < m && !steps[m].gives by {
            if m < n {
                assert(less[m] == steps[m]);
            }
        }
        assert(less[k] == steps[k]);
        k
    } else {
        let k = choose|k: int|
            0 <= k < steps.len() && (#[trigger] steps[k]).input == input
                && sides[steps[k].side as int].name@ == name;
        if k < n {
            assert(less[k] == steps[k]);
        }
        assert forall|m: int|
            0 <= m < steps.len() && m != n && (#[trigger] steps[m]).input == input
                && sides[steps[m].side as int].name@ == name implies n < m && !steps[m].gives by {
            if m < n {
                assert(less[m] == steps[m]);
            }
        }
        n
    }
}

/// Each line that assigns a variable from one field is said of the input of the field, which one
/// step gives the variable.
pub(super) proof fn lemma_line_said(
    l: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    c: usize,
    name: Text,
    input: usize,
)
    requires
        has_sides(l, lines, sides, lines.len() as int),
        are_steps(sides, steps, l.inputs@.len() as int),
        c < lines.len(),
        gives_field(l, *lines[c as int], name, input),
    ensures
        is_said(sides, steps, c, input),
{
    assert(gives_field(l, *lines[c as int], name, input));
}

/// The one member of a set of one.
proof fn lemma_only(set: Set<usize>, one: usize)
    requires
        set.len() == 1,
        set.contains(one),
    ensures
        forall|i: usize| #[trigger] set.contains(i) ==> i == one,
{
    broadcast use vstd::set::group_set_lemmas;

    assert forall|i: usize| #[trigger] set.contains(i) implies i == one by {
        if i != one {
            assert(set.remove(one).len() == 0);
            assert(set.remove(one).contains(i));
            assert(set.remove(one).remove(i).len() < set.remove(one).len());
        }
    }
}

} // verus!

/// The inputs of a set, in their order.
#[verus_spec(r =>
    ensures
        btree_set_inv(set) ==> forall|i: usize| #[trigger] set@.contains(i) <==> r@.contains(i),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::while_let_on_iterator,
        reason = "the proof follows the iterator"
    )
)]
pub(super) fn listed(set: &BTreeSet<usize>) -> Vec<usize> {
    proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
    let mut out = Vec::new();
    let mut inputs = set.iter();
    proof_decl! { let ghost all = inputs.remaining(); let ghost mut j = 0int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= j <= all.len(),
            inputs.remaining() == all.skip(j),
            out@ =~= all.unref().take(j),
        ensures
            out@ =~= all.unref(),
        decreases all.len() - j,
    ))]
    while let Some(input) = inputs.next() {
        proof! { assert(*input == all[j]); }
        out.push(*input);
        proof! { j = j + 1; }
    }
    out
}

/// Whether a set of inputs has no other than one.
#[verus_spec(r =>
    ensures
        btree_set_inv(set) ==> r == forall|i: usize| #[trigger] set@.contains(i) ==> i == input,
)]
fn has_no_other(set: &BTreeSet<usize>, input: usize) -> bool {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp, vstd::set::group_set_lemmas;
        assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
        if set@.len() == 1 && set@.contains(input) {
            lemma_only(set@, input);
        }
        if forall|i: usize| #[trigger] set@.contains(i) ==> i == input {
            if set@.contains(input) {
                assert(set@ =~= Set::empty().insert(input));
            } else {
                assert(set@ =~= Set::empty());
            }
        }
    }
    set.is_empty() || (set.len() == 1 && set.contains(&input))
}

/// Whether an input has every one of some variables, or `outcome` makes it: an outcome is of no
/// event.
#[verus_spec(r =>
    ensures
        r == forall|k: int| 0 <= k < by@.len() ==> held.has((#[trigger] by@[k])@) || outcomes.has(by@[k]@),
)]
fn has_all(by: &[String], held: &Names, outcomes: &Names) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= by@.len(),
            forall|m: int| 0 <= m < k ==> held.has((#[trigger] by@[m])@) || outcomes.has(by@[m]@),
        decreases by@.len() - k,
    ))]
    while k < by.len() {
        let name = by[k].as_str();
        if !held.contains(name) && !outcomes.contains(name) {
            return false;
        }
        k += 1;
    }
    true
}

/// The inputs of a set and of another.
#[verus_spec(r =>
    ensures
        btree_set_inv(&r),
        btree_set_inv(one) ==> forall|i: usize| #[trigger] one@.contains(i) ==> r@.contains(i),
        btree_set_inv(other) ==> forall|i: usize| #[trigger] other@.contains(i) ==> r@.contains(i),
        btree_set_inv(one) && btree_set_inv(other) ==> forall|i: usize| #[trigger]
            r@.contains(i) ==> one@.contains(i) || other@.contains(i),
)]
pub(super) fn both(one: &BTreeSet<usize>, other: &BTreeSet<usize>) -> BTreeSet<usize> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
    }
    let mut all = BTreeSet::new();
    let mine = listed(one);
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= mine@.len(),
            btree_set_inv(&all),
            forall|k: int| 0 <= k < n ==> all@.contains(#[trigger] mine@[k]),
            forall|i: usize| #[trigger] all@.contains(i) ==> mine@.contains(i),
        decreases mine@.len() - n,
    ))]
    while n < mine.len() {
        all.insert(mine[n]);
        proof! { assert(mine@.contains(mine@[n as int])); }
        n += 1;
    }
    let more = listed(other);
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= more@.len(),
            btree_set_inv(&all),
            forall|k: int| 0 <= k < mine@.len() ==> all@.contains(#[trigger] mine@[k]),
            forall|k: int| 0 <= k < n ==> all@.contains(#[trigger] more@[k]),
            forall|i: usize| #[trigger] all@.contains(i) ==> mine@.contains(i) || more@.contains(i),
        decreases more@.len() - n,
    ))]
    while n < more.len() {
        all.insert(more[n]);
        proof! { assert(more@.contains(more@[n as int])); }
        n += 1;
    }
    proof! {
        assert forall|i: usize| btree_set_inv(one) && #[trigger] one@.contains(i) implies all@.contains(i) by {
            assert(mine@.contains(i));
        }
        assert forall|i: usize| btree_set_inv(other) && #[trigger] other@.contains(i) implies all@.contains(i) by {
            assert(more@.contains(i));
        }
    }
    all
}

/// The sides that read each variable.
#[verus_spec]
pub(super) fn readers_of(sides: &[Side]) -> Named<Vec<usize>> {
    let mut readers: Named<Vec<usize>> = Named::default();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= sides@.len(),
        decreases sides@.len() - n,
    ))]
    while n < sides.len() {
        let by = &sides[n].by;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= by@.len(),
            decreases by@.len() - k,
        ))]
        while k < by.len() {
            readers.or_default(by[k].clone()).push(n);
            k += 1;
        }
        n += 1;
    }
    readers
}

/// Each side on each input whose fields it reads.
#[verus_spec(open =>
    requires
        forall|n: int| 0 <= n < sides@.len() ==> btree_set_inv(&(#[trigger] sides@[n]).fields),
    ensures
        btree_set_inv(&open),
        forall|at: (usize, usize)| #[trigger] open@.contains(at) ==> at.0 < sides@.len() && sides@[at.0 as int].fields@.contains(at.1),
        forall|m: int, i: usize| 0 <= m < sides@.len() && #[trigger] sides@[m].fields@.contains(i)
            ==> open@.contains((m as usize, i)),
)]
fn opened(sides: &[Side]) -> BTreeSet<(usize, usize)> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<(usize, usize)>()) by {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
    }
    let mut open: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= sides@.len(),
            forall|n: int| 0 <= n < sides@.len() ==> btree_set_inv(&(#[trigger] sides@[n]).fields),
            btree_set_inv(&open),
            forall|at: (usize, usize)| #[trigger] open@.contains(at) ==> at.0 < sides@.len() && sides@[at.0 as int].fields@.contains(at.1),
            forall|m: int, i: usize| 0 <= m < n && #[trigger] sides@[m].fields@.contains(i)
                ==> open@.contains((m as usize, i)),
        decreases sides@.len() - n,
    ))]
    while n < sides.len() {
        let fields = listed(&sides[n].fields);
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= fields@.len(),
                n < sides@.len(),
                forall|n: int| 0 <= n < sides@.len() ==> btree_set_inv(&(#[trigger] sides@[n]).fields),
                forall|i: usize| #[trigger] sides@[n as int].fields@.contains(i) <==> fields@.contains(i),
                btree_set_inv(&open),
                forall|at: (usize, usize)| #[trigger] open@.contains(at) ==> at.0 < sides@.len() && sides@[at.0 as int].fields@.contains(at.1),
                forall|m: int, i: usize| 0 <= m < n && #[trigger] sides@[m].fields@.contains(i)
                    ==> open@.contains((m as usize, i)),
                forall|h: int| 0 <= h < k ==> open@.contains((n, #[trigger] fields@[h])),
            decreases fields@.len() - k,
        ))]
        while k < fields.len() {
            proof! {
                assert(fields@.contains(fields@[k as int]));
                assert(sides@[n as int].fields@.contains(fields@[k as int]));
            }
            open.insert((n, fields[k]));
            k += 1;
        }
        n += 1;
    }
    open
}

/// No variable on each input.
#[verus_spec(held =>
    ensures
        held@.len() == inputs,
        forall|i: int, name: Text| 0 <= i < inputs ==> !#[trigger] held@[i].has(name),
)]
fn none_held(inputs: usize) -> Vec<Names> {
    let mut held: Vec<Names> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= inputs,
            held@.len() == n,
            forall|i: int, name: Text| 0 <= i < n ==> !#[trigger] held@[i].has(name),
        decreases inputs - n,
    ))]
    while n < inputs {
        held.push(Names::none());
        n += 1;
    }
    held
}

/// Which condition gives which variable to which input, or tests it there,
/// each after those that it reads.
#[verus_spec(r =>
    requires
        sides_put(sides@, inputs as int),
    ensures
        are_steps(sides@, r@, inputs as int),
)]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
pub(super) fn steps_of(sides: &[Side], inputs: usize, outcomes: &Names) -> Vec<Step> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<(usize, usize)>()) by {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
    }
    let readers = readers_of(sides);
    // The sides to look at, on which input: again once it has a variable
    // that the side reads.
    let mut open = opened(sides);
    let mut held = none_held(inputs);
    let mut said: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut steps: Vec<Step> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sides_put(sides@, inputs as int),
            btree_set_inv(&open),
            btree_set_inv(&said),
            held@.len() == inputs,
            steps_right(sides@, steps@),
            forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).input < inputs,
            forall|at: (usize, usize)| #[trigger] open@.contains(at) ==> at.1 < inputs,
            forall|c: usize, i: usize| #[trigger] said@.contains((c, i)) <==> is_said(sides@, steps@, c, i),
            forall|name: Text, i: usize| i < inputs ==>
                #[trigger] held@[i as int].has(name) == is_held(sides@, steps@, name, i),
            forall|m: int, i: usize| 0 <= m < sides@.len() && #[trigger] is_ready(sides@[m], i)
                ==> open@.contains((m as usize, i)) || is_said(sides@, steps@, sides@[m].condition, i),
        ensures
            open@ =~= Set::<(usize, usize)>::empty(),
    ))]
    while let Some((n, input)) = least(&open) {
        open.remove(&(n, input));
        if n >= sides.len() {
            continue;
        }
        let side = &sides[n];
        let known = has_no_other(&side.fields, input) && has_all(&side.by, &held[input], outcomes);
        if !known || said.contains(&(side.condition, input)) {
            continue;
        }
        said.insert((side.condition, input));
        let gives = !held[input].contains(side.name.as_str());
        proof_decl! { let ghost before = steps@; let ghost had = held@; }
        let step = Step {
            side: n,
            input,
            gives,
        };
        proof! { lemma_step_more(sides@, before, step); }
        steps.push(step);
        if gives {
            held[input].insert(side.name.clone());
            if let Some(again) = readers.get(side.name.as_str()) {
                let mut k = 0;
                proof_decl! { let ghost was = open@; }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= again@.len(),
                        input < inputs,
                        btree_set_inv(&open),
                        forall|at: (usize, usize)| #[trigger] open@.contains(at) ==> at.1 < inputs,
                        forall|at: (usize, usize)| #[trigger] was.contains(at) ==> open@.contains(at),
                    decreases again@.len() - k,
                ))]
                while k < again.len() {
                    open.insert((again[k], input));
                    k += 1;
                }
            }
        }
    }
    steps
}

/// The first of what is open.
#[verus_spec(r =>
    requires
        btree_set_inv(open),
    ensures
        match r {
            Some(at) => open@.contains(at),
            None => open@ =~= Set::<(usize, usize)>::empty(),
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::manual_map, reason = "Verus reads no closure here")
)]
fn least(open: &BTreeSet<(usize, usize)>) -> Option<(usize, usize)> {
    proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
    let mut all = open.iter();
    proof_decl! { let ghost was = all.remaining(); }
    if let Some(at) = all.next() {
        proof! {
            assert(was[0] == at);
            assert(was.unref()[0] == *at);
            assert(was.unref().to_set().contains(*at));
        }
        Some(*at)
    } else {
        proof! { assert(was.unref() =~= Seq::empty()); }
        None
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The inputs whose fields or columns a part reads itself.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&r),
            forall|i: usize| #[trigger] r@.contains(i) <==> some_reads(*self, preorder(*part), i),
    )]
    pub(super) fn fields_of(&self, part: &Part) -> BTreeSet<usize> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
                reveal(vstd::laws_cmp::obeys_cmp_ord);
            }
        }
        let mut parts = Vec::new();
        parts_of(part, &mut parts);
        let mut found = BTreeSet::new();
        let mut k = 0;
        proof! { assert(pointed(parts@) =~= preorder(*part)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= parts@.len(),
                pointed(parts@) == preorder(*part),
                btree_set_inv(&found),
                forall|i: usize| #[trigger] found@.contains(i)
                    <==> some_reads(*self, preorder(*part).take(k as int), i),
            decreases parts@.len() - k,
        ))]
        while k < parts.len() {
            let one = parts[k];
            proof! { assert(pointed(parts@)[k as int] == *one); }
            let input = match &one.is {
                Kind::Field(path) => self.input_named(path.of.as_str()),
                Kind::Column(table, _) => {
                    proof! { reveal_strlit("%"); }
                    let mut name = "%".to_owned();
                    name.push_str(table.as_str());
                    self.input_named(name.as_str())
                }
                _ => None,
            };
            proof! {
                assert(forall|i: usize| #[trigger] reads_input(*self, *one, i) ==> input == Some(i));
                assert(input matches Some(i) ==> reads_input(*self, *one, i));
                assert forall|i: usize| #[trigger] some_reads(*self, preorder(*part).take(k + 1), i)
                    == (some_reads(*self, preorder(*part).take(k as int), i) || input == Some(i)) by {
                    lemma_one_more(*self, preorder(*part), k as int, i);
                }
            }
            if let Some(input) = input {
                found.insert(input);
            }
            k += 1;
        }
        proof! { assert(preorder(*part).take(k as int) =~= preorder(*part)); }
        found
    }

    /// What a condition may define, one way round: `side` by `other`.
    #[verus_spec(r =>
        ensures
            r matches Some(made) ==> made.condition == condition && *made.other == *other
                && (side.is matches Kind::Variable(x) && x@ == made.name@)
                && !self.outcomes.has(made.name@)
                && btree_set_inv(&made.fields)
                && forall|i: usize| #[trigger] made.fields@.contains(i)
                    <==> some_reads(*self, preorder(*other), i),
            r matches Some(made) ==> (other.is is Field ==> made.by@.len() == 0),
            r is None && side.is is Variable && other.is is Field ==> {
                ||| input_of(*self, name_of(*side)) is Some
                ||| self.outcomes.has(name_of(*side))
            },
    )]
    fn side_of<'p>(&self, condition: usize, side: &Part, other: &'p Part) -> Option<Side<'p>> {
        let name = bare_variable(side)?;
        let by = placeholder_names(other);
        if self.input_named(name.as_str()).is_some()
            || self.outcomes.contains(name.as_str())
            || is_literal(other)
            || is_among(&by, name.as_str())
        {
            return None;
        }
        let fields = self.fields_of(other);
        Some(Side {
            condition,
            name,
            other,
            by,
            fields,
        })
    }

    /// What each condition may define, and by what.
    #[verus_spec(r =>
        ensures
            forall|n: int| 0 <= n < r@.len() ==> side_right(*self, conditions@, #[trigger] r@[n]),
            sides_put(r@, self.inputs@.len() as int),
            has_sides(*self, conditions@, r@, conditions@.len() as int),
    )]
    pub(super) fn sides<'p>(&self, conditions: &[&'p Part]) -> Vec<Side<'p>> {
        let mut sides: Vec<Side<'p>> = Vec::new();
        let mut condition = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                condition <= conditions@.len(),
                forall|n: int| 0 <= n < sides@.len() ==> side_right(*self, conditions@, #[trigger] sides@[n]),
                has_sides(*self, conditions@, sides@, condition as int),
            decreases conditions@.len() - condition,
        ))]
        while condition < conditions.len() {
            let part = conditions[condition];
            proof_decl! { let ghost before = sides@; }
            if let Kind::Compare(left, Sign::Eq, right, false) = &part.is {
                if let Some(side) = self.side_of(condition, left, right) {
                    sides.push(side);
                    proof! {
                        assert(sides@[before.len() as int].condition == condition);
                    }
                }
                proof_decl! { let ghost mid = sides@; }
                proof! { assert(has_one(*self, mid, condition as int, **left, **right)); }
                if let Some(side) = self.side_of(condition, right, left) {
                    sides.push(side);
                    proof! {
                        assert(sides@[mid.len() as int].condition == condition);
                    }
                }
                proof! {
                    assert(has_one(*self, sides@, condition as int, **right, **left));
                    assert(sides@.len() >= mid.len() && sides@.take(mid.len() as int) =~= mid);
                    assert(mid.take(before.len() as int) =~= before);
                    lemma_sides_more(*self, conditions@, before, mid, sides@, condition as int);
                }
            } else {
                proof! {
                    assert(forall|name: Text, i: usize| !#[trigger] gives_field(*self, *part, name, i));
                    lemma_sides_kept(*self, conditions@, sides@, condition as int);
                }
            }
            condition += 1;
        }
        proof! { lemma_sides_put(*self, conditions@, sides@); }
        sides
    }

    /// Which conditions were definitions.
    #[verus_spec(r =>
        requires
            forall|n: int| 0 <= n < sides@.len() ==> #[trigger] sides@[n].condition < conditions@.len(),
            forall|n: int| 0 <= n < sides@.len() ==> btree_set_inv(&(#[trigger] sides@[n]).fields),
            forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).side < sides@.len(),
        ensures
            are_used(sides@, steps@, r@, conditions@.len() as int, steps@.len() as int),
    )]
    pub(super) fn used_by(
        &self,
        conditions: &[&Part],
        sides: &[Side],
        steps: &[Step],
    ) -> Vec<bool> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp, vstd::set::group_set_lemmas;
        }
        let mut used: Vec<bool> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                used@.len() <= conditions@.len(),
                forall|c: int| 0 <= c < used@.len() ==> !#[trigger] used@[c],
            decreases conditions@.len() - used@.len(),
        ))]
        while used.len() < conditions.len() {
            used.push(false);
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= steps@.len(),
                forall|n: int| 0 <= n < sides@.len() ==> #[trigger] sides@[n].condition < conditions@.len(),
                forall|n: int| 0 <= n < sides@.len() ==> btree_set_inv(&(#[trigger] sides@[n]).fields),
                forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k]).side < sides@.len(),
                are_used(sides@, steps@, used@, conditions@.len() as int, k as int),
            decreases steps@.len() - k,
        ))]
        while k < steps.len() {
            let side = &sides[steps[k].side];
            let c = side.condition;
            if !side.fields.is_empty() || self.settles(steps[k].input, conditions[c]) {
                used[c] = true;
            }
            k += 1;
        }
        used
    }
}

/// Whether a name is one of some.
#[verus_spec(r =>
    ensures
        r == exists|k: int| 0 <= k < names@.len() && (#[trigger] names@[k])@ == name@,
)]
fn is_among(names: &[String], name: &str) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= names@.len(),
            forall|m: int| 0 <= m < k ==> (#[trigger] names@[m])@ != name@,
        decreases names@.len() - k,
    ))]
    while k < names.len() {
        if names[k].as_str() == name {
            return true;
        }
        k += 1;
    }
    false
}

verus! {

/// Whether the conditions said to be definitions are of some of the first `n` steps, with each
/// that such a step has by the fields of an input among them.
pub(super) open spec fn are_used(
    sides: Seq<Side>,
    steps: Seq<Step>,
    used: Seq<bool>,
    len: int,
    n: int,
) -> bool {
    &&& used.len() == len
    &&& forall|c: int|
        0 <= c < len && #[trigger] used[c] ==> exists|k: int|
            0 <= k < n && sides[(#[trigger] steps[k]).side as int].condition == c
    &&& forall|k: int, i: usize|
        0 <= k < n && #[trigger] sides[(#[trigger] steps[k]).side as int].fields@.contains(i)
            ==> used[sides[steps[k].side as int].condition as int]
}

/// Whether the lines said to be definitions each are an equality with a variable for a side, and
/// have each line among them that assigns a variable from one field.
pub(super) open spec fn used_told(l: Lowering, lines: Seq<&Part>, used: Seq<bool>) -> bool {
    &&& used.len() == lines.len()
    &&& forall|c: int|
        0 <= c < lines.len() && #[trigger] used[c] ==> exists|name: Text, other: Part| #[trigger]
            says_side(*lines[c], name, other)
    &&& forall|c: int, name: Text, input: usize|
        0 <= c < lines.len() && #[trigger] gives_field(l, *lines[c], name, input) ==> used[c]
}

/// The conditions that the steps use are the lines that do.
pub(super) proof fn lemma_used(
    l: Lowering,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    used: Seq<bool>,
)
    requires
        forall|n: int| 0 <= n < sides.len() ==> side_right(l, lines, #[trigger] sides[n]),
        has_sides(l, lines, sides, lines.len() as int),
        lines.len() <= usize::MAX,
        are_steps(sides, steps, l.inputs@.len() as int),
        are_used(sides, steps, used, lines.len() as int, steps.len() as int),
    ensures
        used_told(l, lines, used),
{
    assert forall|k: int| 0 <= k < steps.len() implies (#[trigger] steps[k]).side < sides.len() by {
        assert(step_right(sides, steps.take(k), steps[k]));
    }
    assert forall|c: int| 0 <= c < lines.len() && #[trigger] used[c] implies exists|
        name: Text,
        other: Part,
    | #[trigger]
        says_side(*lines[c], name, other) by {
        let k = choose|k: int|
            0 <= k < steps.len() && sides[(#[trigger] steps[k]).side as int].condition == c;
        let side = sides[steps[k].side as int];
        assert(side_right(l, lines, side));
        assert(says_side(*lines[c], side.name@, *side.other));
    }
    assert forall|c: int, name: Text, input: usize|
        0 <= c < lines.len() && #[trigger] gives_field(
            l,
            *lines[c],
            name,
            input,
        ) implies used[c] by {
        lemma_line_said(l, lines, sides, steps, c as usize, name, input);
        let k = choose|k: int|
            0 <= k < steps.len() && (#[trigger] steps[k]).input == input
                && sides[steps[k].side as int].condition == c as usize;
        let side = sides[steps[k].side as int];
        assert(side_right(l, lines, side));
        let other = choose|other: Part| #[trigger]
            says_side(*lines[c], name, other) && (other.is matches Kind::Field(path) && input_of(
                l,
                path.of@,
            ) == Some(input as int));
        assert(*side.other == other);
        lemma_field_reads(l, other, input);
        assert(side.fields@.contains(input));
    }
}

/// One part more to read inputs.
proof fn lemma_one_more(l: Lowering, parts: Seq<Part>, k: int, i: usize)
    requires
        0 <= k < parts.len(),
    ensures
        some_reads(l, parts.take(k + 1), i) == (some_reads(l, parts.take(k), i) || reads_input(
            l,
            parts[k],
            i,
        )),
{
    let (a, b) = (parts.take(k), parts.take(k + 1));
    if some_reads(l, a, i) {
        let m = choose|m: int| 0 <= m < a.len() && reads_input(l, #[trigger] a[m], i);
        assert(b[m] == a[m]);
    }
    if reads_input(l, parts[k], i) {
        assert(b[k] == parts[k]);
    }
    if some_reads(l, b, i) {
        let m = choose|m: int| 0 <= m < b.len() && reads_input(l, #[trigger] b[m], i);
        if m < k {
            assert(a[m] == b[m]);
        }
    }
}

/// A field reads the input of its variable and no other.
proof fn lemma_field_reads(l: Lowering, part: Part, i: usize)
    requires
        part.is is Field,
    ensures
        some_reads(l, preorder(part), i) == (input_of(l, of_field(part)) == Some(i as int)),
{
    super::parts::lemma_preorder(part);
    assert(super::parts::children(part) =~= Seq::empty());
    assert(preorder(part) =~= seq![part]);
    if input_of(l, of_field(part)) == Some(i as int) {
        assert(reads_input(l, preorder(part)[0], i));
    }
}

/// The sides are still those of the lines before one that is none.
proof fn lemma_sides_kept(l: Lowering, lines: Seq<&Part>, sides: Seq<Side>, c: int)
    requires
        0 <= c < lines.len(),
        has_sides(l, lines, sides, c),
        forall|name: Text, i: usize| !#[trigger] gives_field(l, *lines[c], name, i),
    ensures
        has_sides(l, lines, sides, c + 1),
{
}

/// Whether a list of sides has the one that a line is, if `side` is its variable.
spec fn has_one(l: Lowering, sides: Seq<Side>, c: int, side: Part, other: Part) -> bool {
    side.is is Variable && other.is is Field && input_of(l, name_of(side)) is None
        && !l.outcomes.has(name_of(side)) ==> exists|k: int|
        0 <= k < sides.len() && (#[trigger] sides[k]).condition == c && sides[k].name@ == name_of(
            side,
        ) && sides[k].by@.len() == 0 && *sides[k].other == other
}

/// The sides of one line more, an equality.
proof fn lemma_sides_more(
    l: Lowering,
    lines: Seq<&Part>,
    before: Seq<Side>,
    mid: Seq<Side>,
    sides: Seq<Side>,
    c: int,
)
    requires
        0 <= c < lines.len(),
        has_sides(l, lines, before, c),
        forall|n: int| 0 <= n < sides.len() ==> side_right(l, lines, #[trigger] sides[n]),
        before.len() <= mid.len() <= sides.len(),
        sides.take(mid.len() as int) == mid,
        mid.take(before.len() as int) == before,
        lines[c].is matches Kind::Compare(left, _, right, _) && has_one(l, mid, c, *left, *right)
            && has_one(l, sides, c, *right, *left),
    ensures
        has_sides(l, lines, sides, c + 1),
{
    assert forall|k: int| 0 <= k < mid.len() implies #[trigger] sides[k] == mid[k] by {
        assert(sides.take(mid.len() as int)[k] == mid[k]);
    }
    assert forall|k: int| 0 <= k < before.len() implies #[trigger] sides[k] == before[k] by {
        assert(mid.take(before.len() as int)[k] == before[k]);
        assert(sides[k] == mid[k]);
    }
    assert forall|at: int, name: Text, input: usize|
        0 <= at < c + 1 && #[trigger] gives_field(l, *lines[at], name, input) implies exists|k: int|

        0 <= k < sides.len() && (#[trigger] sides[k]).condition == at && sides[k].name@ == name
            && is_ready(sides[k], input) by {
        if at < c {
            let k = choose|k: int|
                0 <= k < before.len() && (#[trigger] before[k]).condition == at && before[k].name@
                    == name && is_ready(before[k], input);
            assert(sides[k] == before[k]);
        } else {
            let other = choose|other: Part| #[trigger]
                says_side(*lines[c], name, other) && (other.is matches Kind::Field(path)
                    && input_of(l, path.of@) == Some(input as int));
            if let Kind::Compare(left, _, right, _) = lines[c].is {
                let turned = !(left.is is Variable);
                let list = if turned {
                    sides
                } else {
                    mid
                };
                let k = choose|k: int|
                    0 <= k < list.len() && (#[trigger] list[k]).condition == c && list[k].name@
                        == name && list[k].by@.len() == 0 && *list[k].other == other;
                assert(sides[k] == list[k]);
                assert(side_right(l, lines, sides[k]));
                assert forall|i: usize| #[trigger] sides[k].fields@.contains(i) == (i == input) by {
                    lemma_field_reads(l, other, i);
                }
            }
        }
    }
}

/// The inputs of the sides are inputs.
proof fn lemma_sides_put(l: Lowering, lines: Seq<&Part>, sides: Seq<Side>)
    requires
        forall|n: int| 0 <= n < sides.len() ==> side_right(l, lines, #[trigger] sides[n]),
    ensures
        sides_put(sides, l.inputs@.len() as int),
{
    assert forall|n: int| 0 <= n < sides.len() implies btree_set_inv(&(#[trigger] sides[n]).fields)
        && forall|i: usize| #[trigger] sides[n].fields@.contains(i) ==> i < l.inputs@.len() by {
        assert(side_right(l, lines, sides[n]));
        assert forall|i: usize| #[trigger] sides[n].fields@.contains(i) implies i
            < l.inputs@.len() by {
            let parts = preorder(*sides[n].other);
            let k = choose|k: int| 0 <= k < parts.len() && reads_input(l, #[trigger] parts[k], i);
            match parts[k].is {
                Kind::Field(path) => lemma_input_below(l.inputs@, path.of@, 0),
                Kind::Column(table, _) => lemma_input_below(l.inputs@, "%"@ + table@, 0),
                _ => {},
            }
        }
    }
}

/// The input of a variable is one of them.
proof fn lemma_input_below(inputs: Seq<Input>, name: Text, from: int)
    ensures
        input_from(inputs, name, from) matches Some(i) ==> 0 <= i < inputs.len(),
    decreases inputs.len() - from,
{
    if 0 <= from < inputs.len() && inputs[from].var@ != name {
        lemma_input_below(inputs, name, from + 1);
    }
}

} // verus!
