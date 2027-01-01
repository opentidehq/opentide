//! What is known of each part of a regular expression: how many characters it
//! takes, how many groups it holds, and whether engines agree on it
//! (specs/mir.md, "Regular expressions", "What is not read").

#![cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::many_single_char_names,
        reason = "a pattern `p`, a dialect `d`, flags `f` and places `i`, `j`, `k`, as the definition has them"
    )
)]

use vstd::prelude::*;

use opentide_semantics::pattern::How;
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Tree, captures, narrowest, widest};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{agreed, fixed, has_lazy, may_repeat, repeats_group};
use opentide_semantics::words::Dialect;

use crate::tree::Node;
#[cfg(verus_keep_ghost)]
use crate::tree::{count_of, in_order, is_behind, number_of, part_of, tree_of};

/// What is known of a part.
#[verus_verify]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::struct_excessive_bools, reason = "each is a fact of its own")
)]
pub(crate) struct Facts {
    /// The fewest characters it takes.
    pub least: usize,
    /// The most, `None` when no number is.
    pub most: Option<usize>,
    /// How many groups of it capture.
    pub held: usize,
    /// Whether it is a place or a look around.
    pub is_place: bool,
    /// Whether a lazy repetition stands in it.
    pub lazy: bool,
    /// Whether it holds a group that a repetition holds already.
    pub repeats: bool,
    /// Whether each of its alternatives has a fixed length.
    pub fixed: bool,
    /// Whether engines agree on it.
    pub agreed: bool,
}

verus! {

/// Whether this is what is to be known of a tree.
pub(crate) open(crate) spec fn describes(d: Dialect, t: Tree, x: Facts) -> bool {
    &&& narrowest(t) == x.least
    &&& widest(t) == number_of(x.most)
    &&& captures(t) == x.held
    &&& x.is_place == (t is At || t is Ahead || t is Behind)
    &&& has_lazy(t) == x.lazy
    &&& repeats_group(t) == x.repeats
    &&& fixed(t) == x.fixed
    &&& agreed(d, t) == x.agreed
}

/// Whether it is for each part up to one.
pub(crate) open(crate) spec fn describe(d: Dialect, of: Seq<Node>, facts: Seq<Facts>) -> bool {
    forall|i: int| 0 <= i < facts.len() ==> describes(d, #[trigger] tree_of(of, i as nat), facts[i])
}

} // verus!

/// Whether a number is one that may not be.
#[verus_spec(r =>
    ensures
        r == (number_of(a) == Some(b as nat)),
)]
fn is_just(a: Option<usize>, b: usize) -> bool {
    match a {
        Some(a) => a == b,
        None => false,
    }
}

/// Whether engines agree on a repetition of something.
#[verus_spec(r =>
    ensures
        forall|t: Tree| describes(d, t, *x) ==> r == #[trigger] may_repeat(
            d,
            t,
            least as nat,
            count_of(most),
            how,
        ),
)]
fn is_repeated(d: Dialect, x: &Facts, least: u32, most: Option<u32>, how: How) -> bool {
    let held = x.held > 0;
    let never = matches!(most, Some(0));
    let again = !never && !matches!(most, Some(1));
    let empty = again && x.least == 0;
    if x.is_place || (held && never) || (empty && (most.is_some() || least > 1)) {
        return false;
    }
    match d {
        Dialect::Java => {
            !(matches!(how, How::Possessive) && (held || least > 1))
                && !(again && (x.held > 1 || x.repeats))
                && !(empty && held && is_just(x.most, 0))
        }
        Dialect::Re2 | Dialect::Kusto | Dialect::Rust => !(empty && x.lazy),
        Dialect::Oniguruma => !(empty && held),
        _ => true,
    }
}

/// The sum of two numbers that may not be.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => number_of(r) == match (number_of(a), number_of(b)) {
                (Some(a), Some(b)) => Some(a + b),
                _ => None,
            },
            None => true,
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::option_option,
        reason = "no size at all is not a size that has no number"
    )
)]
fn both(a: Option<usize>, b: Option<usize>) -> Option<Option<usize>> {
    match (a, b) {
        (Some(a), Some(b)) => match a.checked_add(b) {
            Some(n) => Some(Some(n)),
            None => None,
        },
        _ => Some(None),
    }
}

/// What is known of one that is made of no other.
#[verus_spec(r =>
    ensures
        r == (Facts {
            least,
            most,
            held: 0,
            is_place: false,
            lazy: false,
            repeats: false,
            fixed: number_of(most) == Some(least as nat),
            agreed: true,
        }),
)]
fn plain(least: usize, most: Option<usize>) -> Facts {
    Facts {
        least,
        most,
        held: 0,
        is_place: false,
        lazy: false,
        repeats: false,
        fixed: is_just(most, least),
        agreed: true,
    }
}

/// What is known of a part when it is of those it is made of; `None` when a
/// number is past those that this computer has.
#[verus_spec(r =>
    requires
        in_order(of@),
        i < of@.len(),
        facts@.len() == i,
        describe(d, of@, facts@),
    ensures
        r matches Some(x) ==> describes(d, tree_of(of@, i as nat), x),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "one arm for each kind of part")
)]
fn known(d: Dialect, of: &Vec<Node>, facts: &Vec<Facts>, i: usize) -> Option<Facts> {
    proof! { assert(is_behind(of@[i as int], i as nat)); }
    Some(match &of[i] {
        Node::Empty => plain(0, Some(0)),
        Node::One(..) => plain(1, Some(1)),
        Node::At(_) => Facts {
            is_place: true,
            ..plain(0, Some(0))
        },
        Node::Back(..) | Node::Number(..) => plain(0, None),
        Node::Row(a, b) => {
            let (x, y) = (&facts[*a], &facts[*b]);
            proof! {
                assert(describes(d, tree_of(of@, *a as nat), *x));
                assert(describes(d, tree_of(of@, *b as nat), *y));
            }
            let least = x.least.checked_add(y.least)?;
            let most = both(x.most, y.most)?;
            Facts {
                least,
                most,
                held: x.held.checked_add(y.held)?,
                is_place: false,
                lazy: x.lazy || y.lazy,
                repeats: x.repeats || y.repeats,
                fixed: is_just(most, least),
                agreed: x.agreed && y.agreed,
            }
        }
        Node::Either(a, b) => {
            let (x, y) = (&facts[*a], &facts[*b]);
            proof! {
                assert(describes(d, tree_of(of@, *a as nat), *x));
                assert(describes(d, tree_of(of@, *b as nat), *y));
            }
            Facts {
                least: if x.least <= y.least { x.least } else { y.least },
                most: match (x.most, y.most) {
                    (Some(a), Some(b)) => Some(if a <= b { b } else { a }),
                    _ => None,
                },
                held: x.held.checked_add(y.held)?,
                is_place: false,
                lazy: x.lazy || y.lazy,
                repeats: x.repeats || y.repeats,
                fixed: is_just(x.most, x.least) && y.fixed,
                agreed: x.agreed && y.agreed,
            }
        }
        Node::Both(a, b) => {
            let (x, y) = (&facts[*a], &facts[*b]);
            proof! {
                assert(describes(d, tree_of(of@, *a as nat), *x));
                assert(describes(d, tree_of(of@, *b as nat), *y));
            }
            Facts {
                held: x.held.checked_add(y.held)?,
                lazy: x.lazy || y.lazy,
                repeats: x.repeats || y.repeats,
                ..plain(0, None)
            }
        }
        Node::Not(a) => {
            let x = &facts[*a];
            proof! { assert(describes(d, tree_of(of@, *a as nat), *x)); }
            Facts {
                held: x.held,
                lazy: x.lazy,
                repeats: x.repeats,
                ..plain(0, None)
            }
        }
        Node::Group(number, a) => {
            let x = &facts[*a];
            proof! { assert(describes(d, tree_of(of@, *a as nat), *x)); }
            Facts {
                least: x.least,
                most: x.most,
                held: x.held.checked_add(if number.is_some() { 1 } else { 0 })?,
                is_place: false,
                lazy: x.lazy,
                repeats: x.repeats,
                fixed: is_just(x.most, x.least),
                agreed: x.agreed,
            }
        }
        Node::Atomic(a) => {
            let x = &facts[*a];
            proof! { assert(describes(d, tree_of(of@, *a as nat), *x)); }
            Facts {
                least: x.least,
                most: x.most,
                held: x.held,
                is_place: false,
                lazy: x.lazy,
                repeats: x.repeats,
                fixed: is_just(x.most, x.least),
                agreed: x.agreed && (!matches!(d, Dialect::Java) || x.held == 0),
            }
        }
        Node::Ahead(a, negated) => {
            let x = &facts[*a];
            proof! { assert(describes(d, tree_of(of@, *a as nat), *x)); }
            Facts {
                held: x.held,
                is_place: true,
                lazy: x.lazy,
                repeats: x.repeats,
                agreed: x.agreed && (!(*negated || matches!(d, Dialect::Java)) || x.held == 0),
                ..plain(0, Some(0))
            }
        }
        Node::Behind(a, _, _, _) => {
            let x = &facts[*a];
            proof! { assert(describes(d, tree_of(of@, *a as nat), *x)); }
            Facts {
                held: x.held,
                is_place: true,
                lazy: x.lazy,
                repeats: x.repeats,
                agreed: x.agreed && x.held == 0 && (matches!(d, Dialect::Java) || x.fixed),
                ..plain(0, Some(0))
            }
        }
        Node::Repeat(a, least, most, how, _) => {
            let x = &facts[*a];
            proof! { assert(describes(d, tree_of(of@, *a as nat), *x)); }
            let fewest = x.least.checked_mul(*least as usize)?;
            let greatest = if is_just(x.most, 0) || matches!(most, Some(0)) {
                Some(0)
            } else {
                match (x.most, most) {
                    (Some(n), Some(most)) => Some(n.checked_mul(*most as usize)?),
                    _ => None,
                }
            };
            Facts {
                least: fewest,
                most: greatest,
                held: x.held,
                is_place: false,
                lazy: matches!(how, How::Lazy) || x.lazy,
                repeats: x.held > 0 || x.repeats,
                fixed: is_just(greatest, fewest),
                agreed: x.agreed && is_repeated(d, x, *least, *most, *how),
            }
        }
    })
}

/// What is known of each part; `None` when a number is past those that this
/// computer has.
#[verus_spec(r =>
    requires
        in_order(of@),
    ensures
        r matches Some(facts) ==> facts@.len() == of@.len() && describe(d, of@, facts@),
)]
pub(crate) fn facts_of(d: Dialect, of: &Vec<Node>) -> Option<Vec<Facts>> {
    let mut facts: Vec<Facts> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            in_order(of@),
            i <= of@.len(),
            facts@.len() == i,
            describe(d, of@, facts@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let next = known(d, of, &facts, i)?;
        facts.push(next);
        i += 1;
    }
    Some(facts)
}
