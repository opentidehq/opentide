//! What Elasticsearch settles of a condition before it reads an event, as the pipes need it:
//! whether an event query asks for something (`meaning::pipes::settled`).
//!
//! A mark that says a condition is true of every event, or false of every event, or that its
//! events are read, is what the meaning says of it; where the meaning does not say (`Unsure`),
//! the mark claims nothing and the pipes are asked.
#[cfg(verus_keep_ghost)]
use crate::eql::condition::lemma_literal_shape;
use crate::eql::condition::{Settled, compared_literals};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{constant, constants};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::pipes::{
    Settled as Said, before_events, literal, paired, reads, settled as said,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{is_numeric, literal_in};
#[cfg(verus_keep_ghost)]
use crate::indexed::itself;
use opentide_eql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

verus! {

/// What a mark says: that the condition is true of every event, or false of every event, or that
/// its events are read, as the meaning has it.
pub(in crate::eql) open(in crate::eql) spec fn marks(e: Expr, r: Settled) -> bool {
    match r {
        Settled::Is(b) => if b {
            said(e) is True
        } else {
            said(e) is False
        },
        Settled::No => said(e) is Reads,
        Settled::Unsure => true,
    }
}

/// Whether the meaning's `reads` of an expression is that of its parts, by the kind it is.
proof fn lemma_reads_parts(node: Expr)
    ensures
        match node.says {
            Says::Signed { .. } | Says::Math(..) | Says::Compare(..) | Says::Call { .. } => reads(
                node,
            ) == exists|i: int|
                0 <= i < parts_of(node).len() && reads(#[trigger] parts_of(node)[i]),
            Says::Among { of, .. } => reads(node) == reads(*of),
            _ => true,
        },
{
    match node.says {
        Says::Signed { of, .. } => {
            assert(parts_of(node)[0] == *of);
        },
        Says::Compare(left, _, right) => {
            assert(parts_of(node)[0] == *left);
            assert(parts_of(node)[1] == *right);
        },
        Says::Math(one, rest) => {
            let parts = parts_of(node);
            assert(parts[0] == *one);
            if exists|i: int| 0 <= i < rest@.len() && reads(#[trigger] rest@[i].1) {
                let i = choose|i: int| 0 <= i < rest@.len() && reads(#[trigger] rest@[i].1);
                assert(parts[i + 1] == rest@[i].1);
            }
            if exists|i: int| 0 <= i < parts.len() && reads(#[trigger] parts[i]) {
                let i = choose|i: int| 0 <= i < parts.len() && reads(#[trigger] parts[i]);
                if i > 0 {
                    assert(parts[i] == rest@[i - 1].1);
                }
            }
        },
        Says::Call { name, folded, args } => {
            assert(parts_of(node) == args@);
        },
        _ => {},
    }
}

/// A part that is read makes the sign, run of arithmetic, comparison or call read.
proof fn lemma_reads_part(node: Expr, i: int)
    requires
        node.says is Signed || node.says is Math || node.says is Compare || node.says is Call,
        0 <= i < parts_of(node).len(),
        reads(parts_of(node)[i]),
    ensures
        reads(node),
{
    lemma_reads_parts(node);
    let part = parts_of(node)[i];
    assert(exists|j: int| 0 <= j < parts_of(node).len() && reads(#[trigger] parts_of(node)[j])) by {
        assert(reads(parts_of(node)[i]));
    }
}

/// A literal reads nothing.
proof fn lemma_literal_reads_nothing(of: Expr)
    requires
        literal_in(of) is Some,
    ensures
        !reads(of),
    decreases of,
{
    if let Says::Signed { of: x, .. } = of.says {
        assert(is_smaller_than(*x, of));
        lemma_literal_reads_nothing(*x);
    }
}

/// Whether the events of an expression are read: a field that is not optional, in the parts that
/// the meaning looks into.
#[verus_spec(r =>
    ensures
        r == reads(*node),
    decreases node, 1nat,
)]
pub(in crate::eql) fn reads_here(node: &Expr) -> bool {
    match &node.says {
        Says::Field { optional, .. } => !*optional,
        Says::Unnamed(_) => true,
        Says::Among { of, .. } => reads_here(of),
        Says::Signed { .. } => reads_in_parts(node),
        Says::Math(..) => reads_in_parts(node),
        Says::Compare(..) => reads_in_parts(node),
        Says::Call { .. } => reads_in_parts(node),
        _ => false,
    }
}

/// Whether the events are read in the parts of a sign, a run of arithmetic, a comparison or a
/// call.
#[verus_spec(r =>
    requires
        node.says is Signed || node.says is Math || node.says is Compare || node.says is Call,
    ensures
        r == reads(*node),
    decreases node, 0nat,
)]
fn reads_in_parts(node: &Expr) -> bool {
    proof! { lemma_reads_parts(*node); }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            node.says is Signed || node.says is Math || node.says is Compare || node.says is Call,
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !reads(#[trigger] parts_of(*node)[i]),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if reads_here(parts[n]) {
            proof! { lemma_reads_part(*node, n as int); }
            return true;
        }
        n += 1;
    }
    false
}

/// What a comparison of two literals says, where `compared_literals` settles it.
#[verifier::spinoff_prover]
proof fn lemma_compared(
    node: Expr,
    left: Expr,
    sign: opentide_eql::reading::Sign,
    right: Expr,
    b: bool,
)
    requires
        node.says == Says::Compare(Box::new(left), sign, Box::new(right)),
        literal_in(left) is Some && literal_in(right) is Some,
        forall|q: Asked| #[trigger]
            constants(q, itself(literal_in(left)->0), sign, itself(literal_in(right)->0)) == Some(
                b,
            ),
        sign is Eq || sign is Ne || is_numeric(itself(literal_in(left)->0)) && is_numeric(
            itself(literal_in(right)->0),
        ),
    ensures
        said(node) == if b {
            Said::True
        } else {
            Said::False
        },
{
    let q = before_events();
    lemma_literal_shape(q, left);
    lemma_literal_shape(q, right);
    if !(sign is Eq || sign is Ne) {
        assert(!paired(left));
        assert(!paired(right));
    }
    assert(constants(q, constant(q, left), sign, constant(q, right)) == Some(b));
    assert(literal(left) && literal(right));
}

/// What is settled of a condition before an event is read, as the meaning says it; `Unsure`
/// claims nothing.
#[verus_spec(r =>
    ensures
        marks(*node, r),
    decreases node, 1nat,
)]
pub(in crate::eql) fn settled_here(node: &Expr) -> Settled {
    match &node.says {
        Says::Bool(b) => Settled::Is(*b),
        Says::Not(of) => match settled_here(of) {
            Settled::Is(b) => Settled::Is(!b),
            other => other,
        },
        Says::And(parts) => {
            proof_with! { Ghost(*node) }
            connected_here(parts, false)
        },
        Says::Or(parts) => {
            proof_with! { Ghost(*node) }
            connected_here(parts, true)
        },
        Says::Compare(left, sign, right) => {
            let r = compared_literals(left, *sign, right);
            if matches!(r, Settled::Is(_)) {
                proof! {
                    if let Settled::Is(b) = r {
                        lemma_compared(*node, **left, *sign, **right, b);
                    }
                }
                return r;
            }
            proof! {
                if literal_in(**left) is Some {
                    lemma_literal_reads_nothing(**left);
                }
                if literal_in(**right) is Some {
                    lemma_literal_reads_nothing(**right);
                }
            }
            if reads_here(node) {
                Settled::No
            } else {
                Settled::Unsure
            }
        },
        _ => if reads_here(node) {
            Settled::No
        } else {
            Settled::Unsure
        },
    }
}

/// What a part that decides the whole is to the meaning: true of an `or`, false of an `and`.
spec fn deciding(decides: bool) -> Said {
    if decides {
        Said::True
    } else {
        Said::False
    }
}

/// A part that decides makes the whole what it is.
proof fn lemma_decided(node: Expr, decides: bool)
    requires
        if decides {
            node.says is Or
        } else {
            node.says is And
        },
        exists|i: int|
            0 <= i < parts_of(node).len() && said(#[trigger] parts_of(node)[i]) == deciding(
                decides,
            ),
    ensures
        said(node) == deciding(decides),
{
    match node.says {
        Says::And(of) => assert(of@ == parts_of(node)),
        Says::Or(of) => assert(of@ == parts_of(node)),
        _ => {},
    }
}

/// Parts that are none of those, and one of them is read, make the whole read.
proof fn lemma_read(node: Expr, decides: bool)
    requires
        if decides {
            node.says is Or
        } else {
            node.says is And
        },
        forall|i: int|
            0 <= i < parts_of(node).len() ==> said(#[trigger] parts_of(node)[i]) == deciding(
                !decides,
            ) || said(parts_of(node)[i]) is Reads,
        exists|i: int| 0 <= i < parts_of(node).len() && said(#[trigger] parts_of(node)[i]) is Reads,
    ensures
        said(node) is Reads,
{
    match node.says {
        Says::And(of) => assert(of@ == parts_of(node)),
        Says::Or(of) => assert(of@ == parts_of(node)),
        _ => {},
    }
    assert(!exists|i: int|
        0 <= i < parts_of(node).len() && said(#[trigger] parts_of(node)[i]) == deciding(decides));
}

/// What the meaning says of a condition, kept closed where a loop reads it of each part: its
/// definition unfolds, for every part, the reading of a literal.
#[verifier::opaque]
spec fn mark_of(e: Expr) -> Said {
    said(e)
}

/// It is what the meaning says.
proof fn lemma_mark(e: Expr)
    ensures
        mark_of(e) == said(e),
{
    reveal(mark_of);
}

/// Parts that are all the same, and none decides, give the other.
proof fn lemma_plain(node: Expr, decides: bool)
    requires
        if decides {
            node.says is Or
        } else {
            node.says is And
        },
        forall|i: int|
            0 <= i < parts_of(node).len() ==> said(#[trigger] parts_of(node)[i]) == deciding(
                !decides,
            ),
    ensures
        said(node) == deciding(!decides),
{
    match node.says {
        Says::And(of) => assert(of@ == parts_of(node)),
        Says::Or(of) => assert(of@ == parts_of(node)),
        _ => {},
    }
}

/// The same of the parts of a connective, where a part that is `decides` decides the whole.
#[verus_spec(r =>
    with Ghost(node): Ghost<Expr>
    requires
        parts@ == parts_of(node),
        if decides { node.says is Or } else { node.says is And },
    ensures
        marks(node, r),
    decreases node, 0nat,
)]
fn connected_here(parts: &[Expr], decides: bool) -> Settled {
    let (mut found, mut unsure, mut field) = (false, false, false);
    proof! { lemma_parts_smaller(node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@ == parts_of(node),
            forall|i: int| 0 <= i < parts_of(node).len() ==> is_smaller_than(#[trigger] parts_of(node)[i], node),
            found ==> exists|i: int| 0 <= i < n && mark_of(#[trigger] parts_of(node)[i]) == deciding(decides),
            !found && !unsure ==> forall|i: int|
                0 <= i < n ==> mark_of(#[trigger] parts_of(node)[i]) == deciding(!decides) || mark_of(parts_of(node)[i]) is Reads,
            field ==> exists|i: int| 0 <= i < n && mark_of(#[trigger] parts_of(node)[i]) is Reads,
            !found && !unsure && !field ==> forall|i: int|
                0 <= i < n ==> mark_of(#[trigger] parts_of(node)[i]) == deciding(!decides),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(node)[n as int], node)); }
        let part = settled_here(&parts[n]);
        proof! { lemma_mark(parts_of(node)[n as int]); }
        match part {
            Settled::Is(is) if is == decides => found = true,
            Settled::Is(_) => {},
            Settled::Unsure => unsure = true,
            Settled::No => field = true,
        }
        n += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < parts_of(node).len() implies mark_of(
            #[trigger] parts_of(node)[i],
        ) == said(parts_of(node)[i]) by {
            lemma_mark(parts_of(node)[i]);
        }
    }
    if found {
        proof! { lemma_decided(node, decides); }
        Settled::Is(decides)
    } else if unsure {
        Settled::Unsure
    } else if field {
        proof! { lemma_read(node, decides); }
        Settled::No
    } else {
        proof! { lemma_plain(node, decides); }
        Settled::Is(!decides)
    }
}

} // verus!
