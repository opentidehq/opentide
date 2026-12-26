//! That one plain text says what a value with a wildcard at its ends alone asks: `ab*` is a text
//! that starts with `ab`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, contains, ends, fold, glob, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Sym, asks, is_like, itself};
#[cfg(verus_keep_ghost)]
use super::value::{Shape, shaped};

verus! {

/// What the operator of a shape says of two folded texts.
pub(super) open spec fn shape_holds(shape: Shape, s: Text, v: Text) -> bool {
    match shape {
        Shape::Prefix => starts(s, v),
        Shape::Suffix => ends(s, v),
        Shape::Contains => contains(s, v),
        _ => s == v,
    }
}

/// A text is folded character by character.
pub(super) proof fn lemma_folded(case: Case, t: Text)
    requires
        t.len() > 0,
    ensures
        fold(case, t) == fold(case, seq![t[0]]) + fold(case, t.skip(1)),
{
    let one = seq![t[0]];
    assert(t =~= one + t.skip(1));
    match case {
        Case::Full => {
            let f = |c: char| opentide_semantics::unicode::full_fold(c);
            let all = t.map_values(f);
            assert(all =~= seq![f(t[0])] + t.skip(1).map_values(f));
            assert(all.drop_first() =~= t.skip(1).map_values(f));
            assert(all.first() == f(t[0]));
            assert(one.map_values(f) =~= seq![f(t[0])]);
            assert(seq![f(t[0])].flatten() =~= f(t[0])) by {
                assert(seq![f(t[0])].drop_first() =~= Seq::empty());
                reveal_with_fuel(Seq::flatten, 3);
            }
            reveal_with_fuel(Seq::flatten, 2);
            assert(fold(case, t) =~= fold(case, one) + fold(case, t.skip(1)));
        },
        _ => {
            assert(fold(case, t) =~= fold(case, one) + fold(case, t.skip(1)));
        },
    }
}

/// A plain text before some pieces is that text, and then they.
pub(super) proof fn lemma_plain_first(s: Text, t: Text, case: Case, rest: Seq<Piece>)
    ensures
        glob(s, asks(itself(t), case) + rest) == (starts(s, fold(case, t)) && glob(
            s.skip(fold(case, t).len() as int),
            rest,
        )),
    decreases t.len(),
{
    let all = asks(itself(t), case) + rest;
    if t.len() == 0 {
        assert(all =~= rest);
        assert(fold(case, t) =~= Seq::empty()) by {
            assert(t.map_values(|c: char| opentide_semantics::unicode::full_fold(c))
                =~= Seq::empty());
            reveal_with_fuel(Seq::flatten, 1);
        }
        assert(s.skip(0) =~= s);
        assert(s.take(0) =~= fold(case, t));
    } else {
        let (one, more) = (fold(case, seq![t[0]]), fold(case, t.skip(1)));
        lemma_folded(case, t);
        assert(all[0] == Piece::Is(one));
        assert(all.skip(1) =~= asks(itself(t.skip(1)), case) + rest);
        let left = s.skip(one.len() as int);
        lemma_plain_first(left, t.skip(1), case, rest);
        if (one + more).len() <= s.len() {
            assert(left.skip(more.len() as int) =~= s.skip((one + more).len() as int));
            assert(starts(s, one + more) == (starts(s, one) && starts(left, more))) by {
                if starts(s, one + more) {
                    assert(s.take(one.len() as int) =~= (one + more).take(one.len() as int));
                    assert((one + more).take(one.len() as int) =~= one);
                    assert(left.take(more.len() as int) =~= (one + more).skip(one.len() as int));
                    assert((one + more).skip(one.len() as int) =~= more);
                }
                if starts(s, one) && starts(left, more) {
                    assert(s.take((one + more).len() as int) =~= s.take(one.len() as int)
                        + left.take(more.len() as int));
                }
            }
        }
    }
}

/// Any run before some pieces: they match from some place on.
pub(super) proof fn lemma_run_first(s: Text, rest: Seq<Piece>)
    ensures
        glob(s, seq![Piece::Run] + rest) == exists|at: int|
            0 <= at <= s.len() && glob(#[trigger] s.skip(at), rest),
    decreases s.len(),
{
    let all = seq![Piece::Run] + rest;
    assert(all.skip(1) =~= rest);
    assert(s.skip(0) =~= s);
    if s.len() > 0 {
        let less = s.skip(1);
        lemma_run_first(less, rest);
        if glob(less, all) {
            let at = choose|at: int| 0 <= at <= less.len() && glob(#[trigger] less.skip(at), rest);
            assert(less.skip(at) =~= s.skip(at + 1));
        }
        if exists|at: int| 0 <= at <= s.len() && glob(#[trigger] s.skip(at), rest) {
            let at = choose|at: int| 0 <= at <= s.len() && glob(#[trigger] s.skip(at), rest);
            if at > 0 {
                assert(less.skip(at - 1) =~= s.skip(at));
            }
        }
    }
}

/// Any run at the end takes what is left.
proof fn lemma_run_last(s: Text)
    ensures
        glob(s, seq![Piece::Run]),
    decreases s.len(),
{
    let none = Seq::<Piece>::empty();
    assert(seq![Piece::Run] + none =~= seq![Piece::Run]);
    lemma_run_first(s, none);
    assert(s.skip(s.len() as int) =~= Seq::empty());
    assert(glob(s.skip(s.len() as int), none));
}

/// What a value of this shape asks is what its operator says of the text.
pub(super) proof fn lemma_shape(shape: Shape, text: Text, v: Text, case: Case)
    ensures
        is_like(text, shaped(shape, v), case) == shape_holds(
            shape,
            fold(case, text),
            fold(case, v),
        ),
{
    let (s, w) = (fold(case, text), fold(case, v));
    let (one, none, run) = (asks(itself(v), case), Seq::<Piece>::empty(), seq![Piece::Run]);
    match shape {
        Shape::Prefix => {
            assert(asks(shaped(shape, v), case) =~= one + run);
            lemma_plain_first(s, v, case, run);
            lemma_run_last(s.skip(w.len() as int));
        },
        Shape::Suffix => {
            assert(asks(shaped(shape, v), case) =~= run + (one + none));
            lemma_run_first(s, one + none);
            assert forall|at: int| 0 <= at <= s.len() implies glob(
                #[trigger] s.skip(at),
                one + none,
            ) == (s.skip(at) == w) by {
                lemma_whole(s.skip(at), v, case);
            }
            if ends(s, w) {
                assert(glob(s.skip(s.len() - w.len()), one + none));
            }
        },
        Shape::Contains => {
            assert(asks(shaped(shape, v), case) =~= run + (one + run));
            lemma_run_first(s, one + run);
            assert forall|at: int| 0 <= at <= s.len() implies glob(#[trigger] s.skip(at), one + run)
                == starts(s.skip(at), w) by {
                lemma_plain_first(s.skip(at), v, case, run);
                lemma_run_last(s.skip(at).skip(w.len() as int));
            }
        },
        _ => {
            assert(asks(shaped(shape, v), case) =~= one + none);
            lemma_whole(s, v, case);
        },
    }
}

/// A plain text is the whole of another.
proof fn lemma_whole(s: Text, v: Text, case: Case)
    ensures
        glob(s, asks(itself(v), case) + Seq::<Piece>::empty()) == (s == fold(case, v)),
{
    let w = fold(case, v);
    lemma_plain_first(s, v, case, Seq::<Piece>::empty());
    if starts(s, w) && s.skip(w.len() as int).len() == 0 {
        assert(s.take(w.len() as int) =~= s);
    }
    if s == w {
        assert(s.take(w.len() as int) =~= s);
    }
}

} // verus!
