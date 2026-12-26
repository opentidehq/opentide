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
use super::super::says::seen;
#[cfg(verus_keep_ghost)]
use super::super::windows::drafted::{bin_json, lemma_bin_at, lemma_bin_form};
#[cfg(verus_keep_ghost)]
use super::super::windows::frames::{bin_read, lemma_bin, lemma_steps};
#[cfg(verus_keep_ghost)]
use super::super::windows::rows::{Says, read_of};
#[cfg(verus_keep_ghost)]
use super::node::field;
#[cfg(verus_keep_ghost)]
use crate::form::Constant;
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{constant_says, says_term, term_opens};

verus! {

/// Whether a draft of a term is read as nothing but this one.
pub open spec fn is_term(j: formal::Json, x: means::Term) -> bool {
    forall|y: means::Term| #[trigger] says_term(j, y) ==> y == x
}

/// The part of the grid that the time in a column lies in.
pub open spec fn binned(of: Text, s: int) -> means::Term {
    means::Term::Call(
        means::Function::Bin { width: means::Choice::Set(Value::Duration(s)), origin: None },
        seq![field(of)],
        false,
    )
}

/// That, or `sliding` where the time frames of the product slide.
pub open spec fn framed(sliding: means::Term, of: Text, s: int) -> means::Term {
    means::Term::Open(
        means::Open {
            id: "sigma:"@ + "time_frame"@,
            candidates: Some(seq![sliding, binned(of, s)]),
        },
    )
}

/// The one of a step: where time frames slide, how far apart the hits are is all that is asked.
pub open spec fn step_frame(of: Text, s: int) -> means::Term {
    framed(means::Term::Const(Value::Int(0)), of, s)
}

/// What it reads of a row, where `sliding` reads `other`.
pub open spec fn frame_read(
    e: Env,
    other: spec_fn(Record) -> Value,
    of: Text,
    s: int,
) -> spec_fn(Record) -> Value {
    if on_a_grid(e) {
        bin_read(of, s)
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
    s: int,
    at: Scope,
)
    requires
        term(w, sliding, at) == Ok::<Value, Stop>(other(at.row)),
    ensures
        term(w, framed(sliding, of, s), at) == Ok::<Value, Stop>(
            (frame_read(w.env, other, of, s))(at.row),
        ),
{
    let open = framed(sliding, of, s)->Open_0;
    opentide_semantics::spelled::lemma_open_term(w, open, at);
    super::super::windows::rows::lemma_reads_column(w, of);
    lemma_bin_at(w, of, s, field(of), at);
}

/// The value of a time frame, where the column has a time.
pub open spec fn part_of(t: int, s: int) -> Value {
    Value::Time((t / s) * s)
}

/// Two times have one where they lie in one part of the grid.
pub(super) proof fn lemma_part(row: Record, of: Text, a: int, b: int, s: int)
    requires
        seen(row, of) == Value::Time(a),
        s > 0,
        i64::MIN + s <= a <= i64::MAX,
    ensures
        (bin_read(of, s))(row) == part_of(a, s),
        part_of(a, s) == part_of(b, s) <==> a / s == b / s,
{
    lemma_bin(row, of, a, s);
    lemma_steps(a, b, s);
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
            0 < self.within.0 ==> forall|x: means::Term| #[trigger] is_term(sliding.formal(), x)
                ==> is_term(r.formal(), framed(x, of@, self.within.0 as int)),
    )]
    pub(super) fn frame(&self, sliding: Term, of: &str) -> Term {
        let time = Term::field(of, None);
        proof_decl! { let ghost (other, time_j) = (sliding, time.formal()); }
        let width = self.within.json();
        proof_decl! { let ghost width_j = width; }
        let options = vec![("width", width)];
        proof! { assert(options@ =~= seq![("width", width_j)]); }
        let of_time = vec![time];
        proof_decl! { let ghost arguments = of_time@; }
        let grid = Term::call_with("bin", of_time, options);
        proof_decl! { let ghost grid_j = grid.formal(); }
        proof! {
            let bin = bin_json(time_j, opentide_semantics::text::duration_text(self.within.0 as int));
            assert(arguments.map_values(|t: Term| t.formal()) =~= seq![time_j]);
            assert(grid_j->Object_0 =~= bin->Object_0);
        }
        let why = unknown("time_frame");
        let r = Term::open(&why, sliding, grid);
        proof! {
            let s = self.within.0 as int;
            if 0 < s {
                assert forall|x: means::Term| #[trigger] is_term(other.formal(), x) implies is_term(
                    r.formal(),
                    framed(x, of@, s),
                ) by {
                    assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies y
                        == framed(x, of@, s) by {
                        let open = y->Open_0;
                        let all = open.candidates->0;
                        let made = lemma_bin_form(s, time_j, all[1]);
                        assert(all =~= seq![x, binned(of@, s)]);
                    }
                }
            }
        }
        r
    }
}
