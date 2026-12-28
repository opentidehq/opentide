//! "Which rows of the partition a `window` aggregate reads" (specs/mir.md,
//! "Keys, order and frames"), in every world and scope that these are.

#[cfg(verus_keep_ghost)]
use crate::held::all_held;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{frame_opens, frame_terms, one_term};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Table, each_row, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Placed, distance as formal_distance};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, frame, term as formal_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::framed as formal_framed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;
use opentide_semantics::words::Edges;

#[cfg(verus_keep_ghost)]
use crate::apart::{away_of, end_of, is_between};
use crate::apart::{between, distance};
#[cfg(verus_keep_ghost)]
use crate::chosen::to_ints;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
#[cfg(verus_keep_ghost)]
use crate::given::are_open;
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::module::{Frame, Term};
use crate::option::word;
use crate::ordered::Stood;
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of};
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_more_rows, lemma_no_rows, rows_give};
use crate::scope::{Here, Scope};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::to_value;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, frame_of, term_of};

verus! {

/// A whole number that may be left out, to the definition.
pub open(crate) spec fn int_if(n: Option<i64>) -> Option<int> {
    match n {
        Some(n) => Some(n as int),
        None => None,
    }
}

/// A number, or the closest of 0 to `n`.
pub open(crate) spec fn clamped(at: int, n: nat) -> int {
    if at < 0 {
        0
    } else if at > n {
        n as int
    } else {
        at
    }
}

/// The rows of a part from one distance of row `i` to another.
pub open(crate) spec fn near_of(rows: (Option<int>, Option<int>), part: Seq<Placed>, i: int) -> Seq<
    int,
> {
    let from = match rows.0 {
        Some(a) => clamped(i + a, part.len()),
        None => 0,
    };
    let to = match rows.1 {
        Some(b) => clamped(i + b + 1, part.len()),
        None => part.len() as int,
    };
    if from <= to {
        part.subrange(from, to).map_values(|p: Placed| p.row)
    } else {
        Seq::empty()
    }
}

/// The distances of a frame of rows.
pub open(crate) spec fn rows_in(of: Frame) -> (Option<int>, Option<int>) {
    match of {
        Frame::All => (None, None),
        Frame::Rows(a, b) => (int_if(a), int_if(b)),
        Frame::Span { rows, .. } => match rows {
            Some(rows) => (int_if(rows.0), int_if(rows.1)),
            None => (None, None),
        },
    }
}

/// The row with this number among some, where it is near enough.
pub open(crate) spec fn of_near(
    of: means::Term,
    ends: (Option<Means>, Option<Means>),
    edges: means::Choice<Edges>,
    table: Table,
    near: Seq<int>,
    here: Means,
) -> Family<Seq<int>> {
    |f: World, s: Sees|
        |k: int|
            match formal_term(f, of, s.on(near[k] as nat, table[near[k]].row)) {
                Err(stop) => Err(stop),
                Ok(there) => Ok(
                    match formal_distance(here, there) {
                        None => Seq::empty(),
                        Some(away) => if is_between(away, ends.0, ends.1, taken(f.env, edges)) {
                            seq![near[k]]
                        } else {
                            Seq::empty()
                        },
                    },
                ),
            }
}

/// The rows a frame holds, by what it is.
pub open(crate) spec fn held(
    f: World,
    of: Frame,
    table: Table,
    part: Seq<Placed>,
    i: int,
    s: Sees,
) -> Fate<Seq<int>> {
    let near = near_of(rows_in(of), part, i);
    match of {
        Frame::Span { from, to, of, edges, .. } => match formal_term(
            f,
            term_of(of),
            s.on(part[i].row as nat, table[part[i].row].row),
        ) {
            Err(stop) => Err(stop),
            Ok(here) => each_row(
                near.len(),
                of_near(term_of(of), (end_of(from), end_of(to)), chosen(edges), table, near, here)(
                    f,
                    s,
                ),
            ),
        },
        _ => Ok(near),
    }
}

/// That is what the definition holds.
#[verifier::spinoff_prover]
proof fn lemma_held(f: World, of: Frame, table: Table, part: Seq<Placed>, i: int, s: Sees)
    requires
        0 <= i < part.len(),
    ensures
        formal_framed(frame(f, frame_of(of)), table, part, i, s) == held(f, of, table, part, i, s),
{
    reveal(frame);
    broadcast use each_row_same;

    let own = frame(f, frame_of(of));
    assert(own.rows == rows_in(of));
    assert(Seq::<Placed>::empty().map_values(|p: Placed| p.row) =~= Seq::empty());
}

} // verus!

/// A number, or the closest of 0 to `n`.
#[verus_spec(r =>
    ensures
        r == clamped(at as int, n as nat),
)]
#[expect(clippy::cast_sign_loss, reason = "it is from 0 to a length")]
fn clamp(at: i128, n: usize) -> usize {
    if at < 0 {
        0
    } else if at > n as i128 {
        n
    } else {
        at as usize
    }
}

/// The rows of a part from one distance of row `i` to another.
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>,
        Ghost(many): Ghost<nat>,
    requires
        i < part@.len(),
        all_stand(part@, n, many),
    ensures
        ints_of(r@) == near_of((int_if(from), int_if(to)), all_stood(part@), i as int),
        are_rows(r@, n),
)]
fn around(from: Option<i64>, to: Option<i64>, part: &Vec<Stood>, i: usize) -> Vec<usize> {
    let start = match from {
        Some(a) => clamp(i as i128 + i128::from(a), part.len()),
        None => 0,
    };
    let end = match to {
        Some(b) => clamp(i as i128 + i128::from(b) + 1, part.len()),
        None => part.len(),
    };
    let mut out: Vec<usize> = Vec::new();
    if start > end {
        proof! { assert(ints_of(out@) =~= Seq::empty()); }
        return out;
    }
    let mut k = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= k <= end <= part@.len(),
            all_stand(part@, n, many),
            out@.len() == k - start,
            are_rows(out@, n),
            forall|j: int| 0 <= j < out@.len() ==> #[trigger] out@[j] == part@[start + j].row,
        decreases end - k,
    ))]
    while k < end {
        out.push(part[k].row);
        k += 1;
    }
    proof! {
        assert(ints_of(out@) =~= all_stood(part@).subrange(start as int, end as int).map_values(
            |p: Placed| p.row,
        ));
    }
    out
}

/// Those of some rows whose term is near enough to that of a row.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, frame_terms(frame_of(*p))),
        are_open(*w.env, frame_opens(frame_of(*p))),
        p is Span,
        are_rows(near@, table@.len() as int),
    ensures
        p matches Frame::Span { from, to, of, edges, .. } ==> rows_give(
            *w,
            at,
            of_near(
                term_of(*of),
                (end_of(*from), end_of(*to)),
                chosen(*edges),
                lines_of(table@),
                ints_of(near@),
                value_of(*here),
            ),
            near@.len(),
            to_ints(r),
        ),
        r matches Ok(r) ==> are_rows(r@, table@.len() as int),
    decreases w.left, *p, 1nat,
)]
fn near_enough(
    w: &Here<'_>,
    p: &Frame,
    table: &Vec<Line>,
    near: &Vec<usize>,
    here: &Value,
    at: Scope<'_>,
) -> Result<Vec<usize>, Ended> {
    let Frame::Span {
        from,
        to,
        of,
        edges: open,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let edges = word(w.env, open)?;
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_near(
            term_of(*of),
            (end_of(*from), end_of(*to)),
            chosen(*open),
            lines_of(table@),
            ints_of(near@),
            value_of(*here),
        );
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(ints_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, frame_terms(frame_of(*p))),
            i <= near@.len(),
            *p matches Frame::Span { from: a, to: b, of: own, edges: e, .. } && a == *from && b
                == *to && own == *of && e == *open,
            are_rows(near@, table@.len() as int),
            are_rows(out@, table@.len() as int),
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> taken(
                f.env,
                chosen(*open),
            ) == edges,
            each_one == of_near(
                term_of(*of),
                (end_of(*from), end_of(*to)),
                chosen(*open),
                lines_of(table@),
                ints_of(near@),
                value_of(*here),
            ),
            rows_give(*w, at, each_one, i as nat, Ok(ints_of(out@))),
        decreases near@.len() - i,
    ))]
    while i < near.len() {
        let n = near[i];
        let found = apart_from(w, of, table, n, here, (from, to, edges), at);
        proof_decl! {
            let ghost given = found;
            let ghost was = ints_of(out@);
            let ghost made = match given {
                Ok(true) => Ok(seq![n as int]),
                Ok(false) => Ok(Seq::<int>::empty()),
                Err(why) => Err(why),
            };
        }
        proof! {
            assert(ints_of(near@)[i as int] == n);
            assert(gives(*w, at, each_one, i as int, made));
            lemma_more_rows(*w, at, each_one, i as nat, near@.len(), was, made);
        }
        match found {
            Ok(true) => {
                out.push(n);
                proof! { assert(ints_of(out@) =~= was + seq![n as int]); }
            }
            Ok(false) => {
                proof! { assert(was + Seq::<int>::empty() =~= was); }
            }
            Err(Ended::Row) => {}
            Err(why) => return Err(why),
        }
        i += 1;
    }
    Ok(out)
}

/// Whether a row's term is near enough to a value.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, one_term(term_of(*of))),
        n < table@.len(),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            r,
            match formal_term(f, term_of(*of), s.on(n as nat, lines_of(table@)[n as int].row)) {
                Err(stop) => Err(stop),
                Ok(there) => Ok(
                    match formal_distance(value_of(*here), there) {
                        None => false,
                        Some(away) => is_between(away, end_of(*ends.0), end_of(*ends.1), ends.2),
                    },
                ),
            },
        ),
    decreases w.left, *of, 9nat,
)]
fn apart_from(
    w: &Here<'_>,
    of: &Term,
    table: &Vec<Line>,
    n: usize,
    here: &Value,
    ends: (&Option<Value>, &Option<Value>, Edges),
    at: Scope<'_>,
) -> Result<bool, Ended> {
    let on = Scope {
        row: &table[n].row,
        ..at
    };
    let there = term(w, of, on);
    proof_decl! { let ghost given = to_value(there); }
    proof! {
        assert(lines_of(table@)[n as int] == line_of(table@[n as int]));
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal_term(f, term_of(*of), s.on(n as nat, record_of(*table@[n as int].row))),
        ) by {
            assert(is_here(*w, on, f, s.on(n as nat, record_of(*table@[n as int].row))));
        }
    }
    match there {
        Err(why) => Err(why),
        Ok(there) => Ok(match distance(here, &there) {
            None => false,
            Some(away) => between(&away, ends.0, ends.1, ends.2),
        }),
    }
}

/// The rows of a part that the frame of its row `i` holds.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        all_held(*w, frame_terms(frame_of(*p))),
        are_open(*w.env, frame_opens(frame_of(*p))),
        i < part@.len(),
        all_stand(part@, table@.len() as int, many),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_ints(r),
            #[trigger] formal_framed(
                frame(f, frame_of(*p)),
                lines_of(table@),
                all_stood(part@),
                i as int,
                s,
            ),
        ),
        r matches Ok(r) ==> are_rows(r@, table@.len() as int),
    decreases w.left, *p, 2nat,
)]
pub(crate) fn framed(
    w: &Here<'_>,
    p: &Frame,
    table: &Vec<Line>,
    part: &Vec<Stood>,
    i: usize,
    at: Scope<'_>,
) -> Result<Vec<usize>, Ended> {
    let (from, to) = match p {
        Frame::All | Frame::Span { rows: None, .. } => (None, None),
        Frame::Rows(from, to) => (*from, *to),
        Frame::Span {
            rows: Some(rows), ..
        } => *rows,
    };
    proof_with! { Ghost(table@.len() as int), Ghost(many) }
    let near = around(from, to, part, i);
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost stand = all_stood(part@);
    }
    proof! {
        assert((int_if(from), int_if(to)) == rows_in(*p));
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies #[trigger] formal_framed(
            frame(f, frame_of(*p)),
            lines,
            stand,
            i as int,
            s,
        ) == held(f, *p, lines, stand, i as int, s) by {
            lemma_held(f, *p, lines, stand, i as int, s);
        }
    }
    let Frame::Span { of, .. } = p else {
        return Ok(near);
    };
    let n = part[i].row;
    let on = Scope {
        row: &table[n].row,
        ..at
    };
    let here = term(w, of, on);
    proof_decl! { let ghost given = to_value(here); }
    proof! {
        assert(stand[i as int] == stood_of(part@[i as int]));
        assert(lines[n as int] == line_of(table@[n as int]));
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal_term(f, term_of(*of), s.on(n as nat, record_of(*table@[n as int].row))),
        ) by {
            assert(is_here(*w, on, f, s.on(n as nat, record_of(*table@[n as int].row))));
        }
    }
    let here = here?;
    near_enough(w, p, table, &near, &here, at)
}
