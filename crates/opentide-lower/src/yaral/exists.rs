//! Which event variables `condition` lets a detection have no event of, and
//! the tests it makes of how many there are.
//!
//! `$e` and `#e > 0` hold only of an event that is there; `!$e`, `#e = 0` and
//! one branch of an `or` also hold where there is none. An input that the whole
//! condition cannot hold without is joined with an inner join, and any other
//! with an outer one, above which the condition counts its events.
//!
//! What is proved: what `$e` and `#e` as tests hold of ([`tells_named`]), and that a
//! condition which asks for an event holds of no window without events
//! ([`denies_none`], [`may_hold_of_none`]). Which inputs the condition needs is not.
//!
//! Verus: proved in #5246

#[cfg(verus_keep_ghost)]
use super::boxes::{lemma_same_readable, readable, readable_one, simple};
#[cfg(verus_keep_ghost)]
use super::columns::none_optional;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_still;

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Least;
use opentide_yaral::reading::{Kind, Line, Part, Query, Says};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::columns::reads;
use super::fields::Source;
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, has_own, input_grows, input_of, lemma_same_input, read_term};
#[cfg(verus_keep_ghost)]
use super::joins::is_full;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{counted as counted_of, enough, exists_named};
use super::named::Names;
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{pointed, preorder};
use super::query::{assignment, bare_variable, compared_to_none, counted, part_of, said};
#[cfg(verus_keep_ghost)]
use super::query::{compared, name_viewed, of_part, viewed};
use super::several::some_of;
#[cfg(verus_keep_ghost)]
use super::started::said_by;
use super::{Ctx, Lowering, NEST};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, Predicate, Term, Why};
use crate::lookup::{above_zero, zero};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed, plainly, says};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_literal_tells, tells, true_when, worth};
use crate::words::Truth;

/// The marker of a row of an input whose rows have no id.
#[verus_verify]
pub(super) const ROW: &str = "$row";

/// The operand of `not x` and `!x`.
#[verus_spec(r =>
    ensures
        match r {
            Some(of) => part.is matches Kind::Not(inner) && *inner == *of,
            None => !(part.is is Not),
        },
)]
pub(super) fn denied(part: &Part) -> Option<&Part> {
    match &part.is {
        Kind::Not(of) => Some(of),
        _ => None,
    }
}

verus! {

/// How many of `len` expressions may fail to need an input for all of them still to need it,
/// counted from `least` of them: one more than there are beyond it.
pub(super) open spec fn beyond(len: nat, least: nat) -> nat {
    let top = if len < usize::MAX {
        len + 1
    } else {
        len
    };
    if top >= least {
        (top - least) as nat
    } else {
        0
    }
}

/// Whether as many of `len` parts need an input as it takes, with at least `least` of them.
pub(super) open spec fn quorum(len: nat, least: nat, need: nat) -> bool {
    need >= 1 && need >= beyond(len, least)
}

/// Whether an input has to have an event for a part to be `sense`: `not` turns it around, of
/// `and`, `or` and `N of` all but fewer than are asked have to need it, and a `$e`, an `#e` or a
/// comparison of a count needs what its name stands for where it says something else of no event.
pub(super) open spec fn needs(l: Lowering, part: Part, sense: bool, depth: u32, i: usize) -> bool
    decreases NEST - depth, 0nat,
{
    if depth >= NEST {
        false
    } else {
        match part.is {
            Kind::Not(inner) => needs(l, *inner, !sense, (depth + 1) as u32, i),
            Kind::And(of) => quorum(
                of@.len(),
                if sense {
                    of@.len()
                } else {
                    1
                },
                needing(l, of@, sense, (depth + 1) as u32, i),
            ),
            Kind::Or(of) => quorum(
                of@.len(),
                if sense {
                    1
                } else {
                    of@.len()
                },
                needing(l, of@, sense, (depth + 1) as u32, i),
            ),
            Kind::Of(asked, of) => {
                let least: nat = match asked {
                    Least::Any => 1,
                    Least::All => of@.len(),
                    Least::Number(n) => n as nat,
                    Least::Past => usize::MAX as nat,
                };
                quorum(
                    of@.len(),
                    if sense {
                        least
                    } else {
                        beyond(of@.len(), least)
                    },
                    needing(l, of@, sense, (depth + 1) as u32, i),
                )
            },
            _ => of_part(part) matches Some((name, of_none)) && of_none != sense && stands_on(
                l,
                name,
                i,
            ),
        }
    }
}

/// How many of some parts need an input.
pub(super) open spec fn needing(
    l: Lowering,
    parts: Seq<Part>,
    sense: bool,
    depth: u32,
    i: usize,
) -> nat
    decreases NEST - depth, parts.len(),
{
    if parts.len() == 0 {
        0
    } else {
        needing(l, parts.drop_last(), sense, depth, i) + if needs(
            l,
            parts.last(),
            sense,
            depth,
            i,
        ) {
            1nat
        } else {
            0
        }
    }
}

/// How many of some sets have a number.
pub(super) open spec fn holders(sets: Seq<BTreeSet<usize>>, i: usize) -> nat
    decreases sets.len(),
{
    if sets.len() == 0 {
        0
    } else {
        holders(sets.drop_last(), i) + if sets.last()@.contains(i) {
            1nat
        } else {
            0
        }
    }
}

/// Whether a part names what stands for an input: `$x`, `#x`, or a field of `$x`.
pub(super) open spec fn names_input(l: Lowering, part: Part, i: usize) -> bool {
    match part.is {
        Kind::Field(path) => path.of@.len() > 0 && stands_on(l, path.of@, i),
        Kind::Variable(name) | Kind::Count(name) => stands_on(l, name@, i),
        _ => false,
    }
}

/// Whether a line of `condition` names what stands for an input.
pub(super) open spec fn line_names(l: Lowering, line: Line, i: usize) -> bool {
    line.says matches Says::Part(expr) && exists|j: int|
        0 <= j < preorder(expr).len() && names_input(l, #[trigger] preorder(expr)[j], i)
}

/// Whether a line of `condition` can hold only where an input has an event.
pub(super) open spec fn line_needs(l: Lowering, line: Line, i: usize) -> bool {
    line.says matches Says::Part(expr) && needs(l, expr, true, 0, i)
}

/// Whether a detection may have no event of an input: `condition` names it and no line of it
/// needs it.
pub(super) open spec fn lacks(l: Lowering, lines: Seq<Line>, i: usize) -> bool {
    &&& exists|k: int| 0 <= k < lines.len() && line_names(l, #[trigger] lines[k], i)
    &&& forall|k: int| 0 <= k < lines.len() ==> !line_needs(l, #[trigger] lines[k], i)
}

/// Whether the same names stand for an input in two lowerings.
pub(super) open spec fn stand_alike(a: Lowering, b: Lowering, i: usize) -> bool {
    forall|name: Text| #[trigger] stands_on(a, name, i) == stands_on(b, name, i)
}

/// So the same parts need it.
proof fn lemma_needs_alike(a: Lowering, b: Lowering, part: Part, sense: bool, depth: u32, i: usize)
    requires
        stand_alike(a, b, i),
    ensures
        needs(a, part, sense, depth, i) == needs(b, part, sense, depth, i),
    decreases NEST - depth, 0nat,
{
    if depth < NEST {
        match part.is {
            Kind::Not(of) => lemma_needs_alike(a, b, *of, !sense, (depth + 1) as u32, i),
            Kind::And(of) | Kind::Or(of) | Kind::Of(_, of) => lemma_needing_alike(
                a,
                b,
                of@,
                sense,
                (depth + 1) as u32,
                i,
            ),
            _ => {},
        }
    }
}

proof fn lemma_needing_alike(
    a: Lowering,
    b: Lowering,
    parts: Seq<Part>,
    sense: bool,
    depth: u32,
    i: usize,
)
    requires
        stand_alike(a, b, i),
    ensures
        needing(a, parts, sense, depth, i) == needing(b, parts, sense, depth, i),
    decreases NEST - depth, parts.len(),
{
    if parts.len() > 0 {
        lemma_needing_alike(a, b, parts.drop_last(), sense, depth, i);
        lemma_needs_alike(a, b, parts.last(), sense, depth, i);
    }
}

/// And a detection may lack the same events.
pub(super) proof fn lemma_lacks_alike(a: Lowering, b: Lowering, lines: Seq<Line>, i: usize)
    requires
        stand_alike(a, b, i),
    ensures
        lacks(a, lines, i) == lacks(b, lines, i),
{
    assert forall|k: int| 0 <= k < lines.len() implies line_names(a, #[trigger] lines[k], i)
        == line_names(b, lines[k], i) && line_needs(a, lines[k], i) == line_needs(
        b,
        lines[k],
        i,
    ) by {
        if let Says::Part(expr) = lines[k].says {
            lemma_needs_alike(a, b, expr, true, 0, i);
            assert forall|j: int| 0 <= j < preorder(expr).len() implies names_input(
                a,
                #[trigger] preorder(expr)[j],
                i,
            ) == names_input(b, preorder(expr)[j], i) by {}
            if line_names(a, lines[k], i) {
                let j = choose|j: int|
                    0 <= j < preorder(expr).len() && names_input(
                        a,
                        #[trigger] preorder(expr)[j],
                        i,
                    );
                assert(names_input(b, preorder(expr)[j], i));
            }
            if line_names(b, lines[k], i) {
                let j = choose|j: int|
                    0 <= j < preorder(expr).len() && names_input(
                        b,
                        #[trigger] preorder(expr)[j],
                        i,
                    );
                assert(names_input(a, preorder(expr)[j], i));
            }
        }
    }
    if lacks(a, lines, i) {
        let k = choose|k: int| 0 <= k < lines.len() && line_names(a, #[trigger] lines[k], i);
        assert(line_names(b, lines[k], i));
    }
    if lacks(b, lines, i) {
        let k = choose|k: int| 0 <= k < lines.len() && line_names(b, #[trigger] lines[k], i);
        assert(line_names(a, lines[k], i));
    }
}

} // verus!

/// Those of the first `n` numbers that at least `least` of the sets have.
#[verus_spec(r =>
    ensures
        btree_set_inv(&r),
        least >= 1 && (forall|k: int| #![trigger sets@[k]] 0 <= k < sets@.len() ==> btree_set_inv(&sets@[k]))
            ==> forall|i: usize| #[trigger]
            r@.contains(i) <==> i < n && holders(sets@, i) >= least,
)]
fn shared(sets: &[BTreeSet<usize>], least: usize, n: usize) -> BTreeSet<usize> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
    }
    let mut all = BTreeSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            btree_set_inv(&all),
            least >= 1 && (forall|k: int| #![trigger sets@[k]] 0 <= k < sets@.len() ==> btree_set_inv(&sets@[k]))
                ==> forall|x: usize| #[trigger]
                all@.contains(x) <==> x < i && holders(sets@, x) >= least,
        decreases n - i,
    ))]
    while i < n {
        let mut held: usize = 0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= sets@.len(),
                held <= k,
                (forall|k: int| #![trigger sets@[k]] 0 <= k < sets@.len() ==> btree_set_inv(&sets@[k]))
                    ==> held == holders(sets@.take(k as int), i),
            decreases sets@.len() - k,
        ))]
        while k < sets.len() {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                assert(sets@.take(k + 1).drop_last() =~= sets@.take(k as int));
                assert(sets@.take(k + 1).last() == sets@[k as int]);
            }
            if sets[k].contains(&i) {
                held += 1;
            }
            k += 1;
        }
        proof! { assert(sets@.take(k as int) =~= sets@); }
        if held >= least {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            all.insert(i);
        }
        i += 1;
    }
    all
}

/// Puts the numbers below `n` that `from` has into `into`.
#[verus_spec(
    ensures
        btree_set_inv(old(into)) ==> btree_set_inv(final(into)),
        btree_set_inv(old(into)) && btree_set_inv(from) ==> forall|i: usize| #[trigger]
            final(into)@.contains(i) <==> old(into)@.contains(i) || (i < n && from@.contains(i)),
)]
fn unite(into: &mut BTreeSet<usize>, from: &BTreeSet<usize>, n: usize) {
    proof_decl! { let ghost was = *into; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            btree_set_inv(&was) ==> btree_set_inv(into),
            btree_set_inv(&was) && btree_set_inv(from) ==> forall|x: usize| #[trigger]
                into@.contains(x) <==> was@.contains(x) || (x < i && from@.contains(x)),
        decreases n - i,
    ))]
    while i < n {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        if from.contains(&i) {
            into.insert(i);
        }
        i += 1;
    }
}

verus! {

/// The input that `$e`, `#e` or, for a data table, `#table` names.
pub(super) open spec fn counted_input(l: Lowering, name: Seq<char>) -> Option<int> {
    match input_of(l, name) {
        Some(i) => Some(i),
        None => input_of(l, "%"@ + name),
    }
}

/// Whether a part counts the rows of an input that have neither an id nor, as those of a data
/// table, a number.
pub(super) open spec fn counts_rows(l: Lowering, part: Part) -> bool {
    match part.is {
        Kind::Variable(name) | Kind::Count(name) => counted_input(l, name@) matches Some(i)
            && !has_own(l.inputs@[i].source) && !(l.inputs@[i].source is Table),
        _ => false,
    }
}

/// Whether `$name` or `#name` stands for an input: its own, or, as a placeholder, each that
/// binds it.
pub(super) open spec fn stands_on(l: Lowering, name: Text, i: usize) -> bool {
    match counted_input(l, name) {
        Some(k) => i == k,
        None => l.placeholders.at(name) matches Some(found) && found.inputs@.contains(i),
    }
}

/// Whether a name is that of a placeholder, and of no input.
pub(super) open spec fn counts_variable(l: Lowering, name: Text) -> bool {
    input_of(l, name) is None && l.placeholders.at(name) is Some
}

/// Whether a part counts: `#x`, or a placeholder or a field of one.
pub(super) open spec fn part_counts(l: Lowering, part: Part) -> bool {
    match part.is {
        Kind::Count(_) => true,
        Kind::Variable(v) => counts_variable(l, v@),
        Kind::Field(path) => path.of@.len() > 0 && counts_variable(l, path.of@),
        _ => false,
    }
}

/// Whether a line of `condition` counts.
pub(super) open spec fn line_counts(l: Lowering, line: Line) -> bool {
    match line.says {
        Says::Cross(variables) => exists|i: int|
            0 <= i < variables@.len() && counts_variable(l, (#[trigger] variables@[i])@),
        _ => said_by(line) matches Some(expr) && exists|i: int|
            0 <= i < preorder(expr).len() && part_counts(l, #[trigger] preorder(expr)[i]),
    }
}

/// Whether a line of `outcome` or `condition` may count: where a part of one is `#x`, a placeholder
/// or a field of one.
pub(super) open spec fn may_count(l: Lowering, query: Query) -> bool {
    ||| exists|k: int| 0 <= k < query.outcome@.len() && line_counts(l, #[trigger] query.outcome@[k])
    ||| exists|k: int|
        0 <= k < query.condition@.len() && line_counts(l, #[trigger] query.condition@[k])
}

/// The name that a side of a comparison counts, or asks to be 0 in a window without events.
pub(super) open spec fn zero_side(zero: Names, part: Part) -> Option<Text> {
    match part.is {
        Kind::Count(name) => Some(name@),
        Kind::Variable(name) => if zero.has(name@) {
            Some(name@)
        } else {
            None
        },
        _ => None,
    }
}

/// What a comparison says of a window without events, if that is known.
pub(super) open spec fn compares_of_none(zero: Names, part: Part) -> Option<bool> {
    match part.is {
        Kind::Compare(left, sign, right, _) => match compared(
            |e: Part| zero_side(zero, e),
            *left,
            sign,
            *right,
        ) {
            Some(found) => Some(found.1),
            None => None,
        },
        _ => None,
    }
}

/// The name of `$e` or `#e`.
pub(super) open spec fn named(part: Part) -> Text {
    match part.is {
        Kind::Variable(name) | Kind::Count(name) => name@,
        _ => Seq::empty(),
    }
}

/// Whether the group has a number for `#name`.
pub(super) open spec fn is_counted(q: Asked, name: Text) -> bool {
    q.counts.dom().contains(name) && (q.counts[name] matches Value::Int(n) && n >= 0)
}

/// Whether `$name` is an event, or a data table, that the condition cannot hold
/// without, where the lowering asks how many there are.
pub(super) open spec fn always_there(l: Lowering, ctx: Ctx, part: Part) -> bool {
    &&& part.is is Variable
    &&& !(ctx is Below || ctx is Where)
    &&& !l.outcomes.has(named(part))
    &&& counted_input(l, named(part)) matches Some(i) && none_optional(l, i)
}

/// Whether `$name` or `#name` as a test asks how many there are in the group.
pub(super) open spec fn asks_count(l: Lowering, ctx: Ctx, part: Part) -> bool {
    &&& ctx is Grouped
    &&& !always_there(l, ctx, part)
    &&& part.is is Count || (!l.outcomes.has(named(part)) && (counted_input(l, named(part)) is Some
        || l.placeholders.at(named(part)) is Some))
}

/// Whether `$name` as a test asks for the value of a variable that is no event and
/// that is not counted: an outcome, or a placeholder outside the groups.
pub(super) open spec fn asks_value(l: Lowering, ctx: Ctx, q: Asked, part: Part) -> bool {
    &&& part.is is Variable
    &&& readable_one(l, ctx, q, part)
    &&& !q.counts.dom().contains(named(part)) && !q.of.dom().contains(named(part))
}

/// What `$e` and `#e` need as tests: an event that the condition cannot hold without
/// is there (it is joined so that no row lacks it), the group has a number for
/// what is counted, and a variable that is no event is one that the lowering reads.
pub(super) open spec fn named_ready(l: Lowering, ctx: Ctx, q: Asked, part: Part) -> bool {
    &&& btree_set_inv(&l.optional)
    &&& if always_there(l, ctx, part) {
        exists_named(q, named(part))
    } else if asks_count(l, ctx, part) {
        is_counted(q, named(part))
    } else {
        asks_value(l, ctx, q, part)
    }
}

/// What a lowering that has grown needs of them is what it needed.
pub(super) proof fn lemma_same_named(was: Lowering, is: Lowering, ctx: Ctx, q: Asked, part: Part)
    requires
        grows(was, is),
    ensures
        named_ready(is, ctx, q, part) == named_ready(was, ctx, q, part),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    lemma_same_input(was.inputs@, is.inputs@, named(part), 0);
    lemma_same_input(was.inputs@, is.inputs@, "%"@ + named(part), 0);
    lemma_same_readable(was, is, ctx, q, part);
}

/// What a test of `$e` or `#e` tells where there is one, and what is so where there is
/// none and the part is asked for its value.
pub(super) open spec fn tells_named(
    was: Lowering,
    is: Lowering,
    r: Option<Predicate>,
    ctx: Ctx,
    part: Part,
) -> bool {
    &&& grows(was, is)
    &&& r is None ==> is == was && (ctx is Below || ctx is Where || forall|q: Asked| #[trigger]
        named_ready(was, ctx, q, part) ==> asks_value(was, ctx, q, part))
    &&& r matches Some(p) ==> forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), exists_named(q, named(part))]
        !(ctx is Below || ctx is Where) && fits(is, ctx, q, w, s) && named_ready(was, ctx, q, part)
            ==> true_when(w, p, s, exists_named(q, named(part)))
}

/// What a list needs whose parts are too many: it is a box.
pub(super) open spec fn list_ready(l: Lowering, ctx: Ctx, q: Asked, part: Part) -> bool {
    part.is matches Kind::Of(_, parts) && parts@.len() > 100 ==> readable(l, ctx, q, part, false)
}

} // verus!

impl Lowering<'_, '_> {
    /// The input that `$e`, `#e` or, for a data table, `#table` names.
    #[verus_spec(r =>
        ensures
            match r {
                Some(i) => counted_input(*self, name@) == Some(i as int) && i < self.inputs@.len(),
                None => counted_input(*self, name@) is None,
            },
    )]
    pub(super) fn input_counted(&self, name: &str) -> Option<usize> {
        let own = self.input_named(name);
        if own.is_some() {
            return own;
        }
        proof! { reveal_strlit("%"); }
        let mut table = "%".to_owned();
        table.push_str(name);
        self.input_named(table.as_str())
    }

    /// Whether a side of a comparison is the count of an input whose rows have
    /// no id and no number: how many there are is known only as none or some.
    #[verus_spec(r =>
        ensures
            r == counts_rows(*self, *side),
    )]
    fn has_only_rows(&self, side: &Part) -> bool {
        let (Kind::Variable(name) | Kind::Count(name)) = &side.is else {
            return false;
        };
        match self.input_counted(name.as_str()) {
            Some(input) => !matches!(
                self.inputs[input].source,
                Source::Events | Source::Detections | Source::Table(_)
            ),
            None => false,
        }
    }

    /// Whether a side of a comparison is `0`, written so.
    #[verus_spec(r =>
        ensures
            r == ((side.is matches Kind::Int(n) && n == 0) && self.session.written_at(side.at)
                == "0"@),
    )]
    fn is_written_zero(&self, side: &Part) -> bool {
        matches!(side.is, Kind::Int(0)) && self.session.written(side.at) == "0"
    }

    /// The inputs a variable of the condition stands for: a placeholder, all
    /// those that bind it.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&r),
            forall|i: usize| #[trigger] r@.contains(i) <==> stands_on(*self, name@, i),
    )]
    fn inputs_of(&self, name: &str) -> BTreeSet<usize> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let mut inputs = BTreeSet::new();
        match (self.input_counted(name), self.placeholders.get(name)) {
            (Some(input), _) => {
                inputs.insert(input);
            }
            (None, Some(found)) => {
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= found.inputs@.len(),
                        btree_set_inv(&inputs),
                        forall|i: usize| #[trigger] inputs@.contains(i) <==> exists|j: int|
                            0 <= j < k && #[trigger] found.inputs@[j] == i,
                    decreases found.inputs@.len() - k,
                ))]
                while k < found.inputs.len() {
                    proof! {
                        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                    }
                    proof_decl! { let ghost had = inputs@; }
                    inputs.insert(found.inputs[k]);
                    proof! {
                        let next = found.inputs@[k as int];
                        assert forall|i: usize| #[trigger] inputs@.contains(i) <==> exists|j: int|
                            0 <= j < k + 1 && #[trigger] found.inputs@[j] == i by {
                            assert(inputs@.contains(i) <==> had.contains(i) || i == next);
                        }
                    }
                    k += 1;
                }
                proof! {
                    assert forall|i: usize| #[trigger] inputs@.contains(i) <==> found.inputs@.contains(i) by {}
                }
            }
            (None, None) => {}
        }
        inputs
    }

    /// The inputs that have to have an event for `expr` to be `sense`.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&r),
            forall|i: usize| #[trigger]
                r@.contains(i) ==> needs(*self, *expr, sense, depth, i),
            forall|i: usize| i < self.inputs@.len() && #[trigger] needs(*self, *expr, sense, depth, i)
                ==> r@.contains(i),
        decreases NEST - depth,
    )]
    fn needed(&self, expr: &Part, sense: bool, depth: u32) -> BTreeSet<usize> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        if depth >= NEST {
            return BTreeSet::new();
        }
        if let Some(inner) = denied(expr) {
            let r = self.needed(inner, !sense, depth + 1);
            proof! {
                assert forall|i: usize| #[trigger] needs(*self, *expr, sense, depth, i)
                    == needs(*self, *inner, !sense, (depth + 1) as u32, i) by {}
            }
            return r;
        }
        let (parts, least) = match &expr.is {
            Kind::And(parts) => {
                let all = parts.len();
                (parts.as_slice(), if sense { all } else { 1 })
            }
            Kind::Or(parts) => {
                let all = parts.len();
                (parts.as_slice(), if sense { 1 } else { all })
            }
            Kind::Of(..) => {
                let Some((least, parts)) = some_of(expr) else {
                    return BTreeSet::new();
                };
                let all = parts.len();
                (
                    parts,
                    if sense {
                        least
                    } else {
                        all.saturating_add(1).saturating_sub(least)
                    },
                )
            }
            _ => {
                return match part_of(expr) {
                    // What it says where there is no event is not `sense`.
                    Some((name, of_none)) if of_none != sense => self.inputs_of(name.as_str()),
                    _ => BTreeSet::new(),
                };
            }
        };
        // With at least `least` of them, an input is needed that all but
        // fewer than `least` of them need.
        let mut sets: Vec<BTreeSet<usize>> = Vec::new();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth < NEST,
                k <= parts@.len(),
                sets@.len() == k,
                forall|j: int| #![trigger sets@[j]] 0 <= j < k ==> btree_set_inv(&sets@[j]),
                forall|i: usize| #[trigger]
                    holders(sets@, i) <= needing(*self, parts@.take(k as int), sense, (depth + 1) as u32, i),
                forall|i: usize| i < self.inputs@.len() ==> #[trigger]
                    holders(sets@, i) == needing(*self, parts@.take(k as int), sense, (depth + 1) as u32, i),
            decreases parts@.len() - k,
        ))]
        while k < parts.len() {
            let set = self.needed(&parts[k], sense, depth + 1);
            proof_decl! { let ghost was = sets@; }
            sets.push(set);
            proof! {
                assert(sets@.drop_last() =~= was);
                assert(parts@.take(k + 1).drop_last() =~= parts@.take(k as int));
                assert(parts@.take(k + 1).last() == parts@[k as int]);
                let below = (depth + 1) as u32;
                let next = parts@.take(k + 1);
                assert forall|i: usize| #[trigger] holders(sets@, i) <= needing(*self, next, sense, below, i)
                    && (i < self.inputs@.len() ==> holders(sets@, i) == needing(*self, next, sense, below, i)) by {
                    assert(holders(sets@, i) == holders(was, i) + if set@.contains(i) { 1nat } else { 0 });
                    assert(needing(*self, next, sense, below, i) == needing(*self, parts@.take(k as int), sense, below, i)
                        + if needs(*self, parts@[k as int], sense, below, i) { 1nat } else { 0 });
                    assert(set@.contains(i) ==> needs(*self, parts@[k as int], sense, below, i));
                }
            }
            k += 1;
        }
        proof! { assert(parts@.take(k as int) =~= parts@); }
        let without = parts.len().saturating_add(1).saturating_sub(least);
        let quorum = if without > 1 { without } else { 1 };
        shared(sets.as_slice(), quorum, self.inputs.len())
    }

    /// Finds the inputs a detection may have no event of.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&r),
            forall|i: usize| #[trigger]
                r@.contains(i) <==> i < self.inputs@.len() && lacks(*self, parts.condition@, i),
    )]
    pub(super) fn find_optional(&self, parts: &Query) -> BTreeSet<usize> {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        let count = self.inputs.len();
        let mut named = BTreeSet::new();
        let mut needed = BTreeSet::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.condition@.len(),
                count == self.inputs@.len(),
                btree_set_inv(&named),
                btree_set_inv(&needed),
                forall|i: usize| #[trigger] named@.contains(i) <==> i < count && exists|k: int|
                    0 <= k < n && line_names(*self, #[trigger] parts.condition@[k], i),
                forall|i: usize| #[trigger] needed@.contains(i) <==> i < count && exists|k: int|
                    0 <= k < n && line_needs(*self, #[trigger] parts.condition@[k], i),
            decreases parts.condition@.len() - n,
        ))]
        while n < parts.condition.len() {
            let statement = &parts.condition[n];
            proof! { assert(*statement == parts.condition@[n as int]); }
            proof_decl! {
                let ghost named_before = named@;
                let ghost needed_before = needed@;
            }
            if let Says::Part(expr) = &statement.says {
                let found = self.needed(expr, true, 0);
                unite(&mut needed, &found, count);
                let mut under = Vec::new();
                parts_of(expr, &mut under);
                proof! { assert(pointed(under@) =~= preorder(*expr)); }
                let mut j = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= under@.len(),
                        count == self.inputs@.len(),
                        pointed(under@) == preorder(*expr),
                        btree_set_inv(&named),
                        forall|i: usize| #[trigger] named@.contains(i) <==> named_before.contains(i) || (
                        i < count && exists|m: int|
                            0 <= m < j && names_input(*self, #[trigger] preorder(*expr)[m], i)),
                    decreases under@.len() - j,
                ))]
                while j < under.len() {
                    let part: &Part = under[j];
                    proof! { assert(preorder(*expr)[j as int] == *part); }
                    proof_decl! { let ghost had = named@; }
                    // The variable of a field's path is named too.
                    match &part.is {
                        Kind::Field(path) if path.of.as_str().unicode_len() > 0 => {
                            let found = self.inputs_of(path.of.as_str());
                            unite(&mut named, &found, count);
                        }
                        Kind::Variable(name) | Kind::Count(name) => {
                            let found = self.inputs_of(name.as_str());
                            unite(&mut named, &found, count);
                        }
                        _ => {}
                    }
                    proof! {
                        assert forall|i: usize| #[trigger] named@.contains(i) <==> had.contains(i) || (
                        i < count && names_input(*self, *part, i)) by {}
                    }
                    j += 1;
                }
            }
            proof! {
                let line = parts.condition@[n as int];
                assert forall|i: usize| #[trigger] named@.contains(i) <==> named_before.contains(i) || (
                i < count && line_names(*self, line, i)) by {}
                assert forall|i: usize| #[trigger] needed@.contains(i) <==> needed_before.contains(i) || (
                i < count && line_needs(*self, line, i)) by {}
            }
            n += 1;
        }
        // One the condition does not name has to be there.
        let mut optional = BTreeSet::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= count,
                btree_set_inv(&named),
                btree_set_inv(&needed),
                btree_set_inv(&optional),
                forall|x: usize| #[trigger]
                    optional@.contains(x) <==> x < i && named@.contains(x) && !needed@.contains(x),
            decreases count - i,
        ))]
        while i < count {
            proof! {
                broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            }
            if named.contains(&i) && !needed.contains(&i) {
                optional.insert(i);
            }
            i += 1;
        }
        optional
    }

    /// Whether a rule without `match` has to count, which makes its detections
    /// groups.
    #[verus_spec(r =>
        ensures
            r == exists|k: int|
                0 <= k < parts.condition@.len() && line_counts(*self, #[trigger] parts.condition@[k]),
    )]
    pub(super) fn counts_in(&self, parts: &Query) -> bool {
        self.one_counts(parts.condition.as_slice())
    }

    /// Whether `outcome` or `condition` has a part that may be counted.
    #[verus_spec(r =>
        ensures
            r == may_count(*self, *parts),
    )]
    pub(super) fn may_count(&self, parts: &Query) -> bool {
        self.one_counts(parts.outcome.as_slice()) || self.counts_in(parts)
    }

    /// Whether one of some lines counts.
    #[verus_spec(r =>
        ensures
            r == exists|k: int| 0 <= k < lines@.len() && line_counts(*self, #[trigger] lines@[k]),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus reads no let chains")
    )]
    fn one_counts(&self, lines: &[Line]) -> bool {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= lines@.len(),
                forall|k: int| 0 <= k < n ==> !line_counts(*self, #[trigger] lines@[k]),
            decreases lines@.len() - n,
        ))]
        while n < lines.len() {
            let statement = &lines[n];
            proof! { assert(*statement == lines@[n as int]); }
            if let Says::Cross(variables) = &statement.says {
                if self.counts_a_variable(variables.as_slice()) {
                    return true;
                }
            } else if let Some(expr) = said(statement) {
                if self.counts_under(expr) {
                    return true;
                }
            }
            n += 1;
        }
        false
    }

    /// Whether a name is that of a placeholder, and of no input.
    #[verus_spec(r =>
        ensures
            r == counts_variable(*self, name@),
    )]
    fn is_counted_variable(&self, name: &str) -> bool {
        self.input_named(name).is_none() && self.placeholders.get(name).is_some()
    }

    /// Whether one of some names is.
    #[verus_spec(r =>
        ensures
            r == exists|i: int|
                0 <= i < names@.len() && counts_variable(*self, (#[trigger] names@[i])@),
    )]
    fn counts_a_variable(&self, names: &[String]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                forall|k: int| 0 <= k < i ==> !counts_variable(*self, (#[trigger] names@[k])@),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            if self.is_counted_variable(names[i].as_str()) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether a part, or one in it, counts.
    #[verus_spec(r =>
        ensures
            r == exists|i: int|
                0 <= i < preorder(*expr).len() && part_counts(*self, #[trigger] preorder(*expr)[i]),
    )]
    fn counts_under(&self, expr: &Part) -> bool {
        let mut parts = Vec::new();
        parts_of(expr, &mut parts);
        proof! { assert(pointed(parts@) =~= preorder(*expr)); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                pointed(parts@) == preorder(*expr),
                forall|k: int| 0 <= k < i ==> !part_counts(*self, #[trigger] preorder(*expr)[k]),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            let part: &Part = parts[i];
            proof! { assert(preorder(*expr)[i as int] == *part); }
            let counts = match &part.is {
                Kind::Count(_) => true,
                Kind::Variable(v) => self.is_counted_variable(v.as_str()),
                Kind::Field(path) => {
                    path.of.as_str().unicode_len() > 0 && self.is_counted_variable(path.of.as_str())
                }
                _ => false,
            };
            if counts {
                return true;
            }
            i += 1;
        }
        false
    }

    /// What is missing in a joined row that has no event of an input.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            input < self.inputs@.len() && has_own(self.inputs@[input as int].source) ==> reads(
                r,
                read_term(*self, input as int, "$id"@, ctx),
            ),
            input < self.inputs@.len() && !has_own(self.inputs@[input as int].source) ==> reads(
                r,
                read_term(*self, input as int, ROW@, ctx),
            ),
    )]
    pub(super) fn there(&self, input: usize, ctx: Ctx) -> Term {
        let own = input < self.inputs.len()
            && matches!(
                self.inputs[input].source,
                Source::Events | Source::Detections
            );
        self.named(input, if own { "$id" } else { ROW }, ctx)
    }

    /// `$e` or `#e` as a test of how many there are, or nothing where a part
    /// says something else.
    #[verus_spec(r =>
        ensures
            part.is matches Kind::Compare(left, _, right, _) ==> {
                &&& r is None ==> *final(self) == *old(self)
                &&& r is Some ==> counts_rows(*old(self), *left) || counts_rows(*old(self), *right)
                &&& grows(*old(self), *final(self))
            },
            part.is is Variable || part.is is Count ==> tells_named(*old(self), *final(self), r, ctx, *part),
    )]
    pub(super) fn existence(&mut self, part: &Part, ctx: Ctx) -> Option<Predicate> {
        if let Kind::Compare(left, _, right, _) = &part.is {
            proof! { lemma_still(*self); }
            let rows = self.has_only_rows(left) || self.has_only_rows(right);
            if !rows || self.is_written_zero(left) || self.is_written_zero(right) {
                return None;
            }
            return Some(self.boxed_as(part, "yaral.count", ctx));
        }
        self.existence_of(part, ctx)
    }

    /// The same of `$e` and `#e` alone.
    #[verus_spec(r =>
        ensures
            part.is is Variable || part.is is Count ==> tells_named(*old(self), *final(self), r, ctx, *part),
    )]
    fn existence_of(&mut self, part: &Part, ctx: Ctx) -> Option<Predicate> {
        let at = part.at;
        proof! { lemma_still(*self); }
        proof_decl! { let ghost was = *self; }
        // A count alone states that there is one: `#e > 0`.
        if let Kind::Count(name) = &part.is {
            if !matches!(ctx, Ctx::Grouped) {
                return None;
            }
            return Some(self.some_there(name.as_str(), at));
        }
        let Kind::Variable(name) = &part.is else {
            return None;
        };
        // An outcome is no event, also where a data table has its name.
        if self.outcomes.contains(name.as_str()) {
            return None;
        }
        let input = self.input_counted(name.as_str());
        if input.is_none() && self.placeholders.get(name.as_str()).is_none() {
            return None;
        }
        if self.is_needed(input) {
            let made = Predicate::literal(Truth::True);
            proof_decl! { let ghost first = made; }
            let r = made.at(self.session.place(at), self.session.via());
            proof! {
                assert forall|w: World, s: Scope| #[trigger] true_when(w, r, s, true) by {
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, true) by {
                        lemma_dressed(r.formal(), first.formal(), p);
                        lemma_literal_tells(w, Truth::True, s);
                    }
                }
            }
            return Some(r);
        }
        if !matches!(ctx, Ctx::Grouped) {
            return None;
        }
        Some(self.some_there(name.as_str(), at))
    }

    /// Whether every input may have no event, so that no join can start from
    /// one that has.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r == is_full(*self),
            btree_set_inv(&self.optional) && self.optional@ == Set::<usize>::empty() ==> !r,
    )]
    pub(super) fn all_optional(&self) -> bool {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        self.inputs.len() > 1 && self.optional.len() == self.inputs.len()
    }

    /// Whether an input is one that every row has.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r == (input matches Some(i) && none_optional(*self, i as int)),
    )]
    pub(super) fn is_needed(&self, input: Option<usize>) -> bool {
        let Some(input) = input else {
            return false;
        };
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        !self.optional.contains(&input)
    }

    /// Whether what a variable counts is above 0, in a group.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), Ctx::Grouped, q, w, s), exists_named(q, name@)]
                fits(*final(self), Ctx::Grouped, q, w, s) && is_counted(q, name@) ==> true_when(w, r, s, exists_named(q, name@)),
    )]
    fn some_there(&mut self, name: &str, at: ByteSpan) -> Predicate {
        let count = self.count_of(name, at, Ctx::Grouped);
        proof_decl! { let ghost told = count; }
        let r = above_zero(&self.session, count, zero(), at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, Ctx::Grouped, q, w, s), exists_named(q, name@)]
                fits(*self, Ctx::Grouped, q, w, s) && is_counted(q, name@) implies true_when(w, r, s, exists_named(q, name@)) by {
                let n = counted_of(q, name@)->Int_0;
                assert(worth(w, told, s, Value::Int(n as nat as int)));
                assert(exists_named(q, name@) == (n as nat > 0));
            }
        }
        r
    }

    /// Whether an input's rows have no id, so that two alike cannot be told
    /// from one.
    #[verus_spec(r =>
        ensures
            r == (input < self.inputs@.len() && !has_own(self.inputs@[input as int].source)),
    )]
    pub(super) fn has_no_id(&self, input: usize) -> bool {
        input < self.inputs.len()
            && !matches!(
                self.inputs[input].source,
                Source::Events | Source::Detections
            )
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The box of the windows that have no event.
    #[verus_spec]
    pub(super) fn empty_windows(&self) -> Boxed {
        Boxed::new("yaral.empty_windows", Why::Unsupported, Vec::new())
    }
}

/// Whether the condition may hold of a window without events, whose counts
/// and sums are 0. What is not known may.
#[verus_spec(r =>
    ensures
        denies_none(*parts) ==> !r,
)]
pub(super) fn may_hold_of_none(parts: &Query) -> bool {
    let zero = zero_outcomes(parts);
    if parts.condition.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts.condition@.len(),
            forall|name: Text| #[trigger] zero.has(name) ==> is_outcome(*parts, name),
            forall|k: int| 0 <= k < i ==> !asks_an_event(*parts, #[trigger] parts.condition@[k]),
        decreases parts.condition@.len() - i,
    ))]
    while i < parts.condition.len() {
        let of_none = match &parts.condition[i].says {
            Says::Part(expr) => holds_of_none(expr, &zero, 0),
            Says::Cross(_) | Says::Outer(_) => None,
        };
        if let Some(false) = of_none {
            return false;
        }
        i += 1;
    }
    true
}

/// The outcome variables that are 0 in a window without events.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] r.has(name) ==> is_outcome(*parts, name),
)]
fn zero_outcomes(parts: &Query) -> Names {
    let mut zero = Names::none();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts.outcome@.len(),
            forall|name: Text| #[trigger] zero.has(name) ==> is_outcome(*parts, name),
        decreases parts.outcome@.len() - i,
    ))]
    while i < parts.outcome.len() {
        let line = &parts.outcome[i];
        proof! { assert(line == parts.outcome@[i as int]); }
        i += 1;
        let Some((left, _, right)) = assignment(line) else {
            continue;
        };
        let (Some(name), Kind::Call(call)) = (bare_variable(left), &right.is) else {
            continue;
        };
        let of = call.name.as_str();
        if of == "count" || of == "count_distinct" || of == "sum" {
            zero.insert(name);
        }
    }
    zero
}

verus! {

/// Whether a line of `outcome` is a comparison with this variable on its left.
pub(super) open spec fn is_outcome(query: Query, name: Text) -> bool {
    exists|k: int|
        0 <= k < query.outcome@.len() && ((#[trigger] query.outcome@[k]).says matches Says::Part(
            part,
        ) && part.is matches Kind::Compare(a, _, _, _) && a.is matches Kind::Variable(of) && of@
            == name)
}

/// Whether a part is `$e` of something that `outcome` does not name.
pub(super) open spec fn is_an_event(query: Query, part: Part) -> bool {
    part.is matches Kind::Variable(name) && !is_outcome(query, name@)
}

/// Whether a line of `condition` is `$e`, or has one among the parts of its `and`.
pub(super) open spec fn asks_an_event(query: Query, line: Line) -> bool {
    line.says matches Says::Part(part) && {
        ||| is_an_event(query, part)
        ||| part.is matches Kind::And(parts) && exists|k: int|
            0 <= k < parts@.len() && is_an_event(query, #[trigger] parts@[k])
    }
}

/// Whether `condition` holds of no window without events, as it asks for one: `$e1 and $e2 and
/// $n > 3`.
pub(super) open spec fn denies_none(query: Query) -> bool {
    exists|i: int|
        0 <= i < query.condition@.len() && asks_an_event(query, #[trigger] query.condition@[i])
}

/// What a part of a condition says of a window without events, if that is known: a variable that
/// is no zero outcome and a count are false there, and `not`, `and`, `or` and `N of` go by what
/// their parts say.
pub(super) open spec fn of_none(zero: Names, part: Part, depth: u32) -> Option<bool>
    decreases NEST - depth, 0nat,
{
    if depth >= NEST {
        None
    } else {
        match part.is {
            Kind::Not(inner) => match of_none(zero, *inner, (depth + 1) as u32) {
                Some(holds) => Some(!holds),
                None => None,
            },
            Kind::And(of) => together(zero, of@, false, (depth + 1) as u32),
            Kind::Or(of) => together(zero, of@, true, (depth + 1) as u32),
            Kind::Variable(name) => if zero.has(name@) {
                None
            } else {
                Some(false)
            },
            Kind::Count(_) => Some(false),
            Kind::Compare(..) => compares_of_none(zero, part),
            Kind::Of(asked, of) => {
                let least: nat = match asked {
                    Least::Any => 1,
                    Least::All => of@.len(),
                    Least::Number(n) => n as nat,
                    Least::Past => usize::MAX as nat,
                };
                let held = counting(zero, of@, Some(true), (depth + 1) as u32);
                let unknown = counting(zero, of@, None, (depth + 1) as u32);
                if held >= least {
                    Some(true)
                } else if held + unknown < least {
                    Some(false)
                } else {
                    None
                }
            },
            _ => None,
        }
    }
}

/// What parts say together, of which one that says `decides` says all.
pub(super) open spec fn together(
    zero: Names,
    parts: Seq<Part>,
    decides: bool,
    depth: u32,
) -> Option<bool>
    decreases NEST - depth, parts.len() + 1,
{
    if counting(zero, parts, Some(decides), depth) > 0 {
        Some(decides)
    } else if counting(zero, parts, None, depth) > 0 {
        None
    } else {
        Some(!decides)
    }
}

/// How many of some parts say this of a window without events.
pub(super) open spec fn counting(
    zero: Names,
    parts: Seq<Part>,
    says: Option<bool>,
    depth: u32,
) -> nat
    decreases NEST - depth, parts.len(),
{
    if parts.len() == 0 {
        0
    } else {
        counting(zero, parts.drop_last(), says, depth) + if of_none(zero, parts.last(), depth)
            == says {
            1nat
        } else {
            0
        }
    }
}

/// A part that is counted among the first of some is counted among all.
pub(super) proof fn lemma_counting_grows(
    zero: Names,
    parts: Seq<Part>,
    says: Option<bool>,
    depth: u32,
    n: int,
)
    requires
        0 <= n <= parts.len(),
    ensures
        counting(zero, parts.take(n), says, depth) <= counting(zero, parts, says, depth),
    decreases parts.len(),
{
    if n < parts.len() {
        lemma_counting_grows(zero, parts.drop_last(), says, depth, n);
        assert(parts.drop_last().take(n) =~= parts.take(n));
    } else {
        assert(parts.take(n) =~= parts);
    }
}

/// `2 of ($a, $b, $c)` needs an input exactly where two of the three names stand on it: none does
/// where each stands on an input of its own.
pub(super) proof fn fact_two_of_three(l: Lowering, part: Part, of: Seq<Part>, depth: u32, i: usize)
    requires
        depth + 1 < NEST,
        part.is matches Kind::Of(asked, inner) && asked == Least::Number(2) && inner@ == of,
        of.len() == 3,
        forall|k: int| 0 <= k < 3 ==> (#[trigger] of[k]).is is Variable,
    ensures
        ({
            let on = |k: int| stands_on(l, named(of[k]), i);
            needs(l, part, true, depth, i) == (on(0) && on(1) || on(0) && on(2) || on(1) && on(2))
        }),
{
    let below = (depth + 1) as u32;
    assert forall|k: int| 0 <= k < 3 implies needs(l, #[trigger] of[k], true, below, i)
        == stands_on(l, named(of[k]), i) by {
        assert(of[k].is is Variable);
        assert(of_part(of[k]) == Some((named(of[k]), false)));
    }
    assert(beyond(3, 2) == 2);
    assert(needs(l, part, true, depth, i) == quorum(3, 2, needing(l, of, true, below, i)));
    let (two, one) = (of.drop_last(), of.drop_last().drop_last());
    assert(one.drop_last().len() == 0);
    assert(one.last() == of[0] && two.last() == of[1] && of.last() == of[2]);
    assert(needing(l, one.drop_last(), true, below, i) == 0);
    assert(needing(l, one, true, below, i) == if needs(l, of[0], true, below, i) {
        1nat
    } else {
        0
    });
    assert(needing(l, two, true, below, i) == needing(l, one, true, below, i) + if needs(
        l,
        of[1],
        true,
        below,
        i,
    ) {
        1nat
    } else {
        0
    });
    assert(needing(l, of, true, below, i) == needing(l, two, true, below, i) + if needs(
        l,
        of[2],
        true,
        below,
        i,
    ) {
        1nat
    } else {
        0
    });
}

/// Whether a part is a variable that is none of these.
pub(super) open spec fn is_apart(zero: Names, part: Part) -> bool {
    part.is matches Kind::Variable(name) && !zero.has(name@)
}

} // verus!

/// What a condition says of a window without events, if that is known. `zero`
/// has the outcome variables that are 0 there.
#[verus_spec(r =>
    requires
        depth <= NEST,
    ensures
        r == of_none(*zero, *expr, depth),
        depth < NEST && is_apart(*zero, *expr) ==> r == Some(false),
        depth + 1 < NEST && (expr.is matches Kind::And(parts) && exists|k: int|
            0 <= k < parts@.len() && is_apart(*zero, #[trigger] parts@[k])) ==> r == Some(false),
    decreases 2 * (NEST - depth),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::manual_map,
        reason = "Verus follows a match further than a closure"
    )
)]
fn holds_of_none(expr: &Part, zero: &Names, depth: u32) -> Option<bool> {
    if depth >= NEST {
        return None;
    }
    match &expr.is {
        Kind::Not(inner) => match holds_of_none(inner, zero, depth + 1) {
            Some(holds) => Some(!holds),
            None => None,
        },
        Kind::And(parts) => says_of_none(parts.as_slice(), false, zero, depth + 1),
        Kind::Or(parts) => says_of_none(parts.as_slice(), true, zero, depth + 1),
        Kind::Variable(name) => {
            if zero.contains(name.as_str()) {
                None
            } else {
                Some(false)
            }
        }
        Kind::Count(_) => Some(false),
        Kind::Compare(..) => compares_none(expr, zero),
        Kind::Of(..) => enough_of_none(expr, zero, depth),
        _ => None,
    }
}

/// What parts say together of a window without events, of which one that is `decides` says all.
#[verus_spec(r =>
    requires
        depth <= NEST,
    ensures
        r == together(*zero, parts@, decides, depth),
        depth < NEST && !decides && (exists|k: int|
            0 <= k < parts@.len() && is_apart(*zero, #[trigger] parts@[k])) ==> r == Some(false),
    decreases 2 * (NEST - depth) + 1,
)]
fn says_of_none(parts: &[Part], decides: bool, zero: &Names, depth: u32) -> Option<bool> {
    let mut known = true;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            depth <= NEST,
            depth < NEST && !decides ==> forall|k: int| 0 <= k < i ==> !is_apart(*zero, #[trigger] parts@[k]),
            counting(*zero, parts@.take(i as int), Some(decides), depth) == 0,
            known == (counting(*zero, parts@.take(i as int), None, depth) == 0),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        proof! { assert(parts@.take(i + 1).drop_last() =~= parts@.take(i as int)); }
        match holds_of_none(&parts[i], zero, depth) {
            Some(holds) => {
                if holds == decides {
                    proof! {
                        lemma_counting_grows(*zero, parts@, Some(decides), depth, i + 1);
                    }
                    return Some(decides);
                }
            }
            None => known = false,
        }
        i += 1;
    }
    proof! { assert(parts@.take(i as int) =~= parts@); }
    if known { Some(!decides) } else { None }
}

/// The name that a side counts, or asks to be 0 in a window without events.
#[verus_spec(o =>
    ensures
        name_viewed(o) == zero_side(*zero, *part),
)]
fn name_of_none(zero: &Names, part: &Part) -> Option<String> {
    match counted(part) {
        Some((name, count)) => {
            if count || zero.contains(name.as_str()) {
                Some(name)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The same of a comparison.
#[verus_spec(r =>
    ensures
        r == compares_of_none(*zero, *expr),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::manual_map,
        reason = "Verus follows a match further than a closure"
    )
)]
fn compares_none(expr: &Part, zero: &Names) -> Option<bool> {
    let Kind::Compare(left, sign, right, _) = &expr.is else {
        return None;
    };
    #[cfg(verus_keep_ghost)]
    let named = #[verus_spec(o => ensures name_viewed(o) == zero_side(*zero, *e))]
    |e: &Part| -> Option<String> { name_of_none(zero, e) };
    #[cfg(not(verus_keep_ghost))]
    let named = |e: &Part| name_of_none(zero, e);
    let found = compared_to_none(left, *sign, right, &named);
    proof! {
        let f = |e: Part| zero_side(*zero, e);
        assert(viewed(found) == compared(f, **left, *sign, **right));
    }
    match found {
        Some((_, of_none)) => Some(of_none),
        None => None,
    }
}

/// The same of `2 of ($a, $b, $c)`.
#[verus_spec(r =>
    requires
        depth < NEST,
    ensures
        expr.is is Of ==> r == of_none(*zero, *expr, depth),
        depth + 1 < NEST && (expr.is matches Kind::Of(asked, parts) && 0 < parts@.len() <= 100
            && !enough(asked, 0, parts@.len()) && forall|k: int|
            0 <= k < parts@.len() ==> is_apart(*zero, #[trigger] parts@[k])) ==> r == Some(false),
    decreases 2 * (NEST - depth) - 1,
)]
fn enough_of_none(expr: &Part, zero: &Names, depth: u32) -> Option<bool> {
    let (least, parts) = some_of(expr)?;
    let mut held: usize = 0;
    let mut unknown: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            held + unknown <= i,
            depth < NEST,
            held == counting(*zero, parts@.take(i as int), Some(true), (depth + 1) as u32),
            unknown == counting(*zero, parts@.take(i as int), None, (depth + 1) as u32),
            depth + 1 < NEST && (forall|k: int|
                0 <= k < parts@.len() ==> is_apart(*zero, #[trigger] parts@[k])) ==> held == 0
                && unknown == 0,
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        proof! { assert(parts@.take(i + 1).drop_last() =~= parts@.take(i as int)); }
        match holds_of_none(&parts[i], zero, depth + 1) {
            Some(true) => held += 1,
            Some(false) => {}
            None => unknown += 1,
        }
        i += 1;
    }
    proof! { assert(parts@.take(i as int) =~= parts@); }
    if held >= least {
        Some(true)
    } else if held + unknown < least {
        Some(false)
    } else {
        None
    }
}
