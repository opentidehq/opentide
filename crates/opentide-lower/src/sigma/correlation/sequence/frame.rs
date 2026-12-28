//! The time frame that a row or an occurrence is in, as a part of a key.
//!
//! On a grid that is the part of it that a time lies in. Where time frames slide with the events,
//! which the product decides (`time_frame`), it is what the caller says.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};

#[cfg(verus_keep_ghost)]
use super::super::super::correlated::on_a_grid;
use super::super::super::unknown;
use super::super::Whole;
#[cfg(verus_keep_ghost)]
pub use super::super::grid::is_term;
#[cfg(verus_keep_ghost)]
use super::super::grid::{Grid, is_width, lemma_part_at, part_read, part_term, width_of};
#[cfg(verus_keep_ghost)]
use super::super::says::seen;
#[cfg(verus_keep_ghost)]
use super::super::windows::rows::{Says, read_of};
#[cfg(verus_keep_ghost)]
use super::node::field;
#[cfg(verus_keep_ghost)]
use crate::form::Constant;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{constant_says, says_term, term_opens};

verus! {

/// The key of the grid of the time in a column.
pub open spec fn binned(of: Text, g: Grid) -> means::Term {
    part_term(g, field(of))
}

/// That, or `sliding` where the time frames of the product slide.
pub open spec fn framed(sliding: means::Term, of: Text, g: Grid) -> means::Term {
    means::Term::Open(
        means::Open {
            id: "sigma:"@ + "time_frame"@,
            candidates: Some(seq![sliding, binned(of, g)]),
        },
    )
}

/// The one of a step: where time frames slide, how far apart the hits are is all that is asked.
pub open spec fn step_frame(of: Text, g: Grid) -> means::Term {
    framed(means::Term::Const(Value::Int(0)), of, g)
}

/// What it reads of a row, where `sliding` reads `other`.
pub open spec fn frame_read(e: Env, other: spec_fn(Record) -> Value, of: Text, g: Grid) -> spec_fn(
    Record,
) -> Value {
    if on_a_grid(e) {
        part_read(of, g)
    } else {
        other
    }
}

/// And so it reads a row, wherever it stands.
pub(super) proof fn lemma_framed_reads(
    w: World,
    sliding: means::Term,
    other: spec_fn(Record) -> Value,
    of: Text,
    g: Grid,
    at: Scope,
)
    requires
        term(w, sliding, at) == Ok::<Value, Stop>(other(at.row)),
    ensures
        term(w, framed(sliding, of, g), at) == Ok::<Value, Stop>(
            (frame_read(w.env, other, of, g))(at.row),
        ),
{
    let open = framed(sliding, of, g)->Open_0;
    opentide_semantics::spelled::lemma_open_term(w, open, at);
    super::super::windows::rows::lemma_reads_column(w, of);
    lemma_part_at(w, of, g, field(of), at);
}

/// The constant of a step is read as itself.
pub(super) proof fn lemma_zero(of: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Int(0).says(),
                v,
            )),
    ensures
        is_term(of.formal(), means::Term::Const(Value::Int(0))),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies x
        == means::Term::Const(Value::Int(0)) by {
        crate::told::lemma_constant_is(Constant::Int(0), x->Const_0);
    }
}

} // verus!

impl Whole<'_> {
    /// The part of the grid that the time in the column `of` lies in, or `sliding` where the time
    /// frames of the product slide.
    #[verus_spec(r =>
        ensures
            is_width(width_of(*self)) ==> forall|x: means::Term| #[trigger]
                is_term(sliding.formal(), x) ==> is_term(
                r.formal(),
                framed(x, of@, width_of(*self)),
            ),
    )]
    pub(super) fn frame(&self, sliding: Term, of: &str) -> Term {
        let time = Term::field(of, None);
        proof_decl! { let ghost (other, time_j) = (sliding, time.formal()); }
        let grid = self.grid_key(time);
        proof_decl! { let ghost grid_j = grid.formal(); }
        let why = unknown("time_frame");
        let r = Term::open(&why, sliding, grid);
        proof! {
            let g = width_of(*self);
            if is_width(g) {
                assert(is_term(time_j, field(of@)));
                assert forall|x: means::Term| #[trigger] is_term(other.formal(), x) implies is_term(
                    r.formal(),
                    framed(x, of@, g),
                ) by {
                    assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies y
                        == framed(x, of@, g) by {
                        let open = y->Open_0;
                        let all = open.candidates->0;
                        assert(is_term(grid_j, binned(of@, g)));
                        assert(all =~= seq![x, binned(of@, g)]);
                    }
                }
            }
        }
        r
    }
}
