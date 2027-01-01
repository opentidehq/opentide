//! A glob that is written: a regular expression that takes what `fnmatch`
//! finds.
use opentide_semantics::pattern::alike;
use opentide_semantics::regular::{
    Bit, Span, bit_text, cut, is_bit, is_row, row_text, spans_text, take, takes as bit_takes,
};
use opentide_semantics::text::ascii_lower;
use opentide_semantics::value::Text;
use opentide_semantics::words::Case;
use vstd::prelude::*;

use crate::falco::fnmatch::{Member, Part, finds, fnmatch, has, parts};
use crate::falco::globbed;
use crate::falco::meaning::case_of;

use super::bits::*;
use super::gathered::{
    Piece, Run, all_erased, all_written, canon_all, erased, erased_run, gathered, is_written,
    lemma_gathered, lemma_mirror, same,
};
use super::rows::{are_good, held, is_good, lemma_row, rest, row, takes, wide};
use super::shapes::{are_plain, is_plain, lemma_gathered_plain, lemma_parts_read, slashless};
use super::written::*;

verus! {

/// What stands in the negated bracket of a run besides its members.
pub open spec fn besides(run: Run, path: bool) -> Seq<Span> {
    (if path {
        seq![just(plain('/'))]
    } else {
        Seq::empty()
    }) + (if run.before || run.after {
        Seq::empty()
    } else {
        seq![span(plain('\u{80}'), plain('\u{10ffff}'))]
    })
}

pub open spec fn but_bit(run: Run, path: bool) -> Bit {
    Bit::Class(true, spans_of(run.but[0]) + besides(run, path))
}

pub open spec fn any_if(there: bool, path: bool) -> Seq<Bit> {
    if there {
        seq![Bit::Many(Box::new(any_bit(path)), false)]
    } else {
        Seq::empty()
    }
}

/// A piece as a regular expression.
pub open spec fn bits_of(of: Piece, path: bool) -> Seq<Bit> {
    match of {
        Piece::Text(t) => signs(t),
        Piece::Of(m) => seq![Bit::Class(false, spans_of(m))],
        Piece::Wild(run) => if run.but.len() == 0 {
            bytes_bits(run.marks, run.before, path)
        } else {
            any_if(run.before, path) + seq![but_bit(run, path)] + any_if(run.after, path)
        },
    }
}

pub open spec fn bits_all(of: Seq<Piece>, path: bool) -> Seq<Bit>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        bits_of(of[0], path) + bits_all(of.skip(1), path)
    }
}

// The text.
proof fn lemma_any_if_text(there: bool, path: bool)
    ensures
        row_text(any_if(there, path)) == if there {
            globbed::any(path)
        } else {
            Seq::empty()
        },
        is_row(any_if(there, path)),
{
    lemma_bytes_text(0, there, path);
    assert(bytes_bits(0, there, path) == any_if(there, path));
}

proof fn lemma_but_text(run: Run, folds: bool, path: bool)
    requires
        run.but.len() == 1,
        run.but[0].len() > 0,
        forall|i: int|
            0 <= i < run.but[0].len() ==> is_plain_member(#[trigger] run.but[0][i], folds),
    ensures
        bit_text(but_bit(run, path)) == "[^"@ + globbed::members_text(run.but[0]) + (if path {
            "/"@
        } else {
            Seq::empty()
        }) + (if run.before || run.after {
            Seq::empty()
        } else {
            "\u{80}-\u{10ffff}"@
        }) + "]"@,
        is_bit(but_bit(run, path)),
{
    let of = run.but[0];
    let more = besides(run, path);
    let all = spans_of(of) + more;
    lemma_members(of, folds, 'a');
    lemma_spans_join(spans_of(of), more);
    let slash = if path {
        seq![just(plain('/'))]
    } else {
        Seq::<Span>::empty()
    };
    let wide = if run.before || run.after {
        Seq::<Span>::empty()
    } else {
        seq![span(plain('\u{80}'), plain('\u{10ffff}'))]
    };
    lemma_spans_join(slash, wide);
    reveal_strlit("[^");
    reveal_strlit("]");
    reveal_strlit("/");
    reveal_strlit("\u{80}-\u{10ffff}");
    reveal_with_fuel(spans_text, 3);
    assert(spans_text(slash) =~= if path {
        "/"@
    } else {
        Seq::empty()
    });
    assert(spans_text(wide) =~= if run.before || run.after {
        Seq::empty()
    } else {
        "\u{80}-\u{10ffff}"@
    });
    assert(bit_text(but_bit(run, path)) =~= "[^"@ + (globbed::members_text(of) + (spans_text(slash)
        + spans_text(wide))) + "]"@);
    assert forall|i: int| 0 <= i < all.len() implies opentide_semantics::regular::is_span(
        #[trigger] all[i],
    ) by {
        if i < spans_of(of).len() {
            assert(all[i] == spans_of(of)[i]);
        } else {
            assert(all[i] == more[i - spans_of(of).len()]);
        }
    }
}

proof fn lemma_piece_text(of: Piece, folds: bool, path: bool)
    requires
        is_good(of),
        is_plain(of, folds, path),
        is_written(of),
    ensures
        globbed::piece_text(erased(of), path) == Some(row_text(bits_of(of, path))),
        is_row(bits_of(of, path)),
{
    match of {
        Piece::Text(t) => {
            lemma_signs_text(t);
        },
        Piece::Of(m) => {
            assert forall|i: int| 0 <= i < m.len() implies is_plain_member(
                #[trigger] m[i],
                folds,
            ) by {}
            lemma_members(m, folds, 'a');
            let one = Bit::Class(false, spans_of(m));
            lemma_row_one(one);
            reveal_strlit("[");
            reveal_strlit("]");
            assert(bit_text(one) =~= "["@ + globbed::members_text(m) + "]"@);
        },
        Piece::Wild(run) => {
            let erase = erased_run(run);
            if run.but.len() == 0 {
                assert(erase.but.len() == 0);
                lemma_bytes_text(run.marks, run.before, path);
            } else {
                assert(erase.but[0] == globbed::members_text(run.but[0]));
                assert(run.but[0].len() > 0);
                assert forall|i: int| 0 <= i < run.but[0].len() implies is_plain_member(
                    #[trigger] run.but[0][i],
                    folds,
                ) by {}
                lemma_but_text(run, folds, path);
                let one = but_bit(run, path);
                let (a, b, c) = (any_if(run.before, path), seq![one], any_if(run.after, path));
                lemma_any_if_text(run.before, path);
                lemma_any_if_text(run.after, path);
                lemma_row_one(one);
                lemma_row_text_join(a, b);
                lemma_row_text_join(a + b, c);
                let text = globbed::run_text(erase, path)->0;
                assert(text =~= row_text(a + b + c));
            }
        },
    }
}

proof fn lemma_bits_last(of: Seq<Piece>, path: bool)
    requires
        of.len() > 0,
    ensures
        bits_all(of, path) == bits_all(of.drop_last(), path) + bits_of(of.last(), path),
    decreases of.len(),
{
    if of.len() == 1 {
        assert(of.skip(1) =~= Seq::<Piece>::empty());
        assert(of.drop_last() =~= Seq::<Piece>::empty());
        assert(bits_all(of.skip(1), path) =~= Seq::<Bit>::empty());
        assert(bits_all(of.drop_last(), path) =~= Seq::<Bit>::empty());
        assert(bits_all(of, path) =~= bits_of(of.last(), path));
    } else {
        let more = of.skip(1);
        lemma_bits_last(more, path);
        assert(more.drop_last() =~= of.drop_last().skip(1));
        assert(of.drop_last()[0] == of[0]);
        assert(bits_all(of, path) =~= bits_all(of.drop_last(), path) + bits_of(of.last(), path));
    }
}

/// The pieces that are written are all in order, and their text is that of
/// their parts.
proof fn lemma_pieces_text(of: Seq<Piece>, folds: bool, path: bool)
    requires
        are_good(of),
        are_plain(of, folds, path),
        globbed::pieces_text(all_erased(of), path) is Some,
    ensures
        all_written(of),
        globbed::pieces_text(all_erased(of), path) == Some(row_text(bits_all(of, path))),
        is_row(bits_all(of, path)),
    decreases of.len(),
{
    let e = all_erased(of);
    if of.len() == 0 {
        assert(row_text(bits_all(of, path)) =~= Seq::<char>::empty());
    } else {
        let less = of.drop_last();
        let last = of.last();
        assert(e.drop_last() =~= all_erased(less));
        assert(e.last() == erased(last));
        assert(is_good(of[of.len() - 1]) && is_plain(of[of.len() - 1], folds, path));
        assert(are_good(less)) by {
            assert forall|i: int| 0 <= i < less.len() implies is_good(#[trigger] less[i]) by {
                assert(less[i] == of[i]);
            }
            assert forall|i: int| 0 < i < less.len() && less[i - 1] is Wild implies !(
            #[trigger] less[i] is Wild) by {
                assert(less[i] == of[i]);
                assert(less[i - 1] == of[i - 1]);
            }
        }
        assert forall|i: int| 0 <= i < less.len() implies is_plain(
            #[trigger] less[i],
            folds,
            path,
        ) by {
            assert(less[i] == of[i]);
        }
        lemma_pieces_text(less, folds, path);
        assert(is_written(last)) by {
            if let Piece::Wild(run) = last {
                assert(erased_run(run).but.len() == run.but.len());
            }
        }
        lemma_piece_text(last, folds, path);
        lemma_bits_last(of, path);
        lemma_row_text_join(bits_all(less, path), bits_of(last, path));
        assert forall|i: int| 0 <= i < of.len() implies is_written(#[trigger] of[i]) by {
            if i < less.len() {
                assert(less[i] == of[i]);
            }
        }
    }
}

// What they take.
proof fn lemma_text_slashless(t: Text, case: Case, s: Text, from: int)
    requires
        case is Exact || case is Ascii,
        slashless(t),
        0 <= from,
        from + t.len() <= s.len(),
        forall|k: int| 0 <= k < t.len() ==> alike(case, #[trigger] t[k], s[from + k]),
    ensures
        no_slash(s, from, from + t.len()),
{
    assert forall|k: int| from <= k < from + t.len() implies #[trigger] s[k] != '/' by {
        assert(alike(case, t[k - from], s[from + (k - from)]));
        assert(t[k - from] != '/');
    }
}

/// A class has what some range of it has.
proof fn lemma_class_has(spans: Seq<Span>, case: Case, c: char)
    ensures
        opentide_semantics::regular::has(Bit::Class(false, spans), case, c) == hit(spans, case, c),
{
    let has = opentide_semantics::regular::has(Bit::Class(false, spans), case, c);
    if hit(spans, case, c) {
        let (i, d) = choose|i: int, d: char|
            0 <= i < spans.len() && (#[trigger] spans[i]).low.of <= d <= spans[i].high.of
                && #[trigger] alike(case, d, c);
        assert(spans[i].low.of <= d <= spans[i].high.of && alike(case, d, c));
        assert(has);
    }
    if has {
        let (i, d) = choose|i: int, d: char|
            0 <= i < spans.len() && (#[trigger] spans[i]).low.of <= d <= spans[i].high.of
                && #[trigger] alike(case, d, c);
        assert(spans[i].low.of <= d <= spans[i].high.of && alike(case, d, c));
        assert(hit(spans, case, c));
    }
}

proof fn lemma_class_take(m: Seq<Member>, folds: bool, path: bool, s: Text, from: int, to: int)
    requires
        forall|i: int| 0 <= i < m.len() ==> is_plain_member(#[trigger] m[i], folds),
        path ==> forall|i: int| 0 <= i < m.len() ==> (#[trigger] has(m[i], 0x2f, false)) == false,
        0 <= from <= s.len(),
    ensures
        take(seq![Bit::Class(false, spans_of(m))], case_of(folds), s, from, to) == (to == from + 1
            && to <= s.len() && held(m, s[from], folds) && (path ==> no_slash(s, from, to))),
{
    reveal_with_fuel(bit_takes, 2);
    let one = Bit::Class(false, spans_of(m));
    lemma_take_one(one, case_of(folds), s, from, to);
    if from < s.len() {
        let c = s[from];
        assert forall|i: int| 0 <= i < m.len() implies is_plain_member(#[trigger] m[i], folds) by {}
        lemma_members(m, folds, c);
        lemma_class_has(spans_of(m), case_of(folds), c);
        if path && held(m, c, folds) && c == '/' {
            let i = choose|i: int| 0 <= i < m.len() && has(#[trigger] m[i], c as u8, folds);
            lemma_slash_folded(m[i], folds);
            assert(has(m[i], 0x2f, false) == false);
            assert(false);
        }
    }
}

/// A `/` is no letter, so it is a member in either case or in none.
proof fn lemma_slash_folded(of: Member, folds: bool)
    ensures
        has(of, 0x2f, folds) == has(of, 0x2f, false),
{
    if let Member::Range(low, high) = of {
        assert(0x2fu8 as char == '/');
        assert(ascii_lower('/') == '/');
    }
}

proof fn lemma_but_take(run: Run, folds: bool, path: bool, s: Text, from: int, to: int)
    requires
        run.but.len() == 1,
        forall|i: int|
            0 <= i < run.but[0].len() ==> is_plain_member(#[trigger] run.but[0][i], folds),
        0 <= from <= s.len(),
    ensures
        take(bits_of(Piece::Wild(run), path), case_of(folds), s, from, to) == (takes(
            Piece::Wild(run),
            folds,
            s,
            from,
            to,
        ) && (path ==> no_slash(s, from, to))),
{
    let case = case_of(folds);
    let (before, after, of) = (run.before, run.after, run.but[0]);
    let one = but_bit(run, path);
    let (a, b, c) = (any_if(before, path), seq![one], any_if(after, path));
    let all = bits_of(Piece::Wild(run), path);
    assert(all =~= a + b + c);
    let good = |i: int|
        from <= i < s.len() && !held(of, s[i], folds) && (!before && !after ==> s[i] < '\u{80}')
            && (path ==> s[i] != '/');
    assert forall|i: int| 0 <= i < s.len() implies opentide_semantics::regular::has(
        one,
        case,
        #[trigger] s[i],
    ) == (!held(of, s[i], folds) && (!before && !after ==> s[i] < '\u{80}') && (path ==> s[i]
        != '/')) by {
        lemma_but_has(run, folds, path, s[i]);
    }
    assert forall|i: int, j: int| #[trigger]
        take(b, case, s, i, j) == (j == i + 1 && 0 <= i && j <= s.len()
            && opentide_semantics::regular::has(one, case, s[i])) by {
        reveal_with_fuel(bit_takes, 2);
        lemma_take_one(one, case, s, i, j);
    }
    assert forall|i: int, j: int| #[trigger]
        take(a, case, s, i, j) == (if before {
            0 <= i <= j <= s.len() && (path ==> no_slash(s, i, j))
        } else {
            0 <= i == j <= s.len()
        }) by {
        lemma_any_if_take(before, path, case, s, i, j);
    }
    assert forall|i: int, j: int| #[trigger]
        take(c, case, s, i, j) == (if after {
            0 <= i <= j <= s.len() && (path ==> no_slash(s, i, j))
        } else {
            0 <= i == j <= s.len()
        }) by {
        lemma_any_if_take(after, path, case, s, i, j);
    }
    let want = takes(Piece::Wild(run), folds, s, from, to) && (path ==> no_slash(s, from, to));
    if take(all, case, s, from, to) {
        lemma_take_join(a + b, c, case, s, from, to);
        let mid = choose|mid: int| #[trigger]
            take(a + b, case, s, from, mid) && take(c, case, s, mid, to);
        lemma_take_join(a, b, case, s, from, mid);
        let i = choose|i: int| #[trigger] take(a, case, s, from, i) && take(b, case, s, i, mid);
        assert(opentide_semantics::regular::has(one, case, s[i]));
        assert(!held(of, s[i], folds));
        assert(from <= i < to);
        if path {
            assert forall|k: int| from <= k < to implies #[trigger] s[k] != '/' by {
                if k < i {
                    assert(no_slash(s, from, i));
                } else if k > i {
                    assert(no_slash(s, mid, to));
                }
            }
        }
        assert(takes(Piece::Wild(run), folds, s, from, to));
    }
    if want {
        let i = choose|i: int|
            from <= i < to && !held(of, #[trigger] s[i], folds) && (!before && !after ==> s[i]
                < '\u{80}') && (!before ==> i == from) && (!after ==> to == i + 1);
        assert(opentide_semantics::regular::has(one, case, s[i]));
        assert(take(a, case, s, from, i));
        assert(take(b, case, s, i, i + 1));
        assert(take(c, case, s, i + 1, to));
        lemma_take_join(a, b, case, s, from, i + 1);
        assert(take(a + b, case, s, from, i + 1));
        lemma_take_join(a + b, c, case, s, from, to);
    }
}

proof fn lemma_but_has(run: Run, folds: bool, path: bool, c: char)
    requires
        run.but.len() == 1,
        forall|i: int|
            0 <= i < run.but[0].len() ==> is_plain_member(#[trigger] run.but[0][i], folds),
    ensures
        opentide_semantics::regular::has(but_bit(run, path), case_of(folds), c) == (!held(
            run.but[0],
            c,
            folds,
        ) && (!run.before && !run.after ==> c < '\u{80}') && (path ==> c != '/')),
{
    let case = case_of(folds);
    let of = run.but[0];
    let spans = spans_of(of) + besides(run, path);
    assert(opentide_semantics::regular::has(but_bit(run, path), case, c) == !hit(spans, case, c));
    lemma_members(of, folds, c);
    lemma_hit_join(spans_of(of), besides(run, path), case, c);
    let slash = if path {
        seq![just(plain('/'))]
    } else {
        Seq::<Span>::empty()
    };
    let wide = if run.before || run.after {
        Seq::<Span>::empty()
    } else {
        seq![span(plain('\u{80}'), plain('\u{10ffff}'))]
    };
    lemma_hit_join(slash, wide, case, c);
    if path {
        lemma_hit_one(just(plain('/')), case, c);
        assert(slash =~= seq![just(plain('/'))]);
    }
    if !run.before && !run.after {
        lemma_hit_one(span(plain('\u{80}'), plain('\u{10ffff}')), case, c);
        assert(wide =~= seq![span(plain('\u{80}'), plain('\u{10ffff}'))]);
    }
}

proof fn lemma_any_if_take(there: bool, path: bool, case: Case, s: Text, from: int, to: int)
    requires
        case is Exact || case is Ascii,
    ensures
        take(any_if(there, path), case, s, from, to) == if there {
            0 <= from <= to <= s.len() && (path ==> no_slash(s, from, to))
        } else {
            0 <= from == to <= s.len()
        },
{
    reveal_with_fuel(take, 2);
    if there {
        lemma_take_one(Bit::Many(Box::new(any_bit(path)), false), case, s, from, to);
        lemma_any_take(path, false, case, s, from, to);
    } else {
        assert(any_if(there, path) =~= Seq::<Bit>::empty());
    }
}

proof fn lemma_piece_take(of: Piece, folds: bool, path: bool, s: Text, from: int, to: int)
    requires
        is_good(of),
        is_plain(of, folds, path),
        is_written(of),
        0 <= from <= s.len(),
    ensures
        take(bits_of(of, path), case_of(folds), s, from, to) == (takes(of, folds, s, from, to) && (
        path ==> no_slash(s, from, to))),
{
    match of {
        Piece::Text(t) => {
            lemma_signs_take(t, case_of(folds), s, from, to);
            if path && takes(of, folds, s, from, to) {
                lemma_text_slashless(t, case_of(folds), s, from);
            }
        },
        Piece::Of(m) => {
            assert forall|i: int| 0 <= i < m.len() implies is_plain_member(
                #[trigger] m[i],
                folds,
            ) by {}
            if path {
                assert forall|i: int| 0 <= i < m.len() implies (#[trigger] has(m[i], 0x2f, false))
                    == false by {
                    assert(is_plain_member(m[i], folds));
                }
            }
            lemma_class_take(m, folds, path, s, from, to);
        },
        Piece::Wild(run) => {
            if run.but.len() == 0 {
                lemma_bytes_take(run.marks, run.before, path, case_of(folds), s, from, to);
            } else {
                assert(run.but[0].len() > 0);
                assert forall|i: int| 0 <= i < run.but[0].len() implies is_plain_member(
                    #[trigger] run.but[0][i],
                    folds,
                ) by {}
                lemma_but_take(run, folds, path, s, from, to);
            }
        },
    }
}

/// The parts of the pieces of a text are all good.
proof fn lemma_behind(of: Seq<Piece>, folds: bool, path: bool)
    requires
        of.len() > 0,
        are_good(of),
        are_plain(of, folds, path),
        all_written(of),
    ensures
        are_good(of.skip(1)),
        are_plain(of.skip(1), folds, path),
        all_written(of.skip(1)),
        is_good(of[0]),
        is_plain(of[0], folds, path),
        is_written(of[0]),
{
    let more = of.skip(1);
    assert forall|i: int| 0 <= i < more.len() implies is_good(#[trigger] more[i]) by {
        assert(more[i] == of[i + 1]);
    }
    assert forall|i: int| 0 <= i < more.len() implies is_plain(#[trigger] more[i], folds, path) by {
        assert(more[i] == of[i + 1]);
    }
    assert forall|i: int| 0 <= i < more.len() implies is_written(#[trigger] more[i]) by {
        assert(more[i] == of[i + 1]);
    }
    assert forall|i: int| 0 < i < more.len() && more[i - 1] is Wild implies !(
    #[trigger] more[i] is Wild) by {
        assert(more[i] == of[i + 1]);
        assert(more[i - 1] == of[i]);
    }
}

proof fn lemma_row_inside(of: Seq<Piece>, folds: bool, s: Text, from: int, to: int)
    requires
        row(of, folds, s, from, to),
    ensures
        0 <= from <= to <= s.len(),
    decreases of.len(),
{
    reveal_with_fuel(row, 2);
    if of.len() > 0 {
        let mid = choose|mid: int| #[trigger]
            takes(of[0], folds, s, from, mid) && row(of.skip(1), folds, s, mid, to);
        lemma_row_inside(of.skip(1), folds, s, mid, to);
    }
}

proof fn lemma_all_take(of: Seq<Piece>, folds: bool, path: bool, s: Text, from: int, to: int)
    requires
        are_good(of),
        are_plain(of, folds, path),
        all_written(of),
        0 <= from <= s.len(),
    ensures
        take(bits_all(of, path), case_of(folds), s, from, to) == (row(of, folds, s, from, to) && (
        path ==> no_slash(s, from, to))),
    decreases of.len(),
{
    let case = case_of(folds);
    reveal_with_fuel(take, 2);
    reveal_with_fuel(row, 2);
    if of.len() == 0 {
        assert(bits_all(of, path) =~= Seq::<Bit>::empty());
    } else {
        let (a, b) = (bits_of(of[0], path), bits_all(of.skip(1), path));
        lemma_behind(of, folds, path);
        lemma_take_join(a, b, case, s, from, to);
        if take(a + b, case, s, from, to) {
            let mid = choose|mid: int| #[trigger]
                take(a, case, s, from, mid) && take(b, case, s, mid, to);
            lemma_piece_take(of[0], folds, path, s, from, mid);
            lemma_all_take(of.skip(1), folds, path, s, mid, to);
            lemma_row_inside(of.skip(1), folds, s, mid, to);
            assert(takes(of[0], folds, s, from, mid));
            if path {
                assert forall|k: int| from <= k < to implies #[trigger] s[k] != '/' by {
                    if k < mid {
                        assert(no_slash(s, from, mid));
                    } else {
                        assert(no_slash(s, mid, to));
                    }
                }
            }
        }
        if row(of, folds, s, from, to) && (path ==> no_slash(s, from, to)) {
            let mid = choose|mid: int| #[trigger]
                takes(of[0], folds, s, from, mid) && row(of.skip(1), folds, s, mid, to);
            lemma_row_inside(of.skip(1), folds, s, mid, to);
            lemma_piece_take(of[0], folds, path, s, from, mid);
            lemma_all_take(of.skip(1), folds, path, s, mid, to);
            assert(path ==> no_slash(s, from, mid));
            assert(path ==> no_slash(s, mid, to));
            assert(take(a, case, s, from, mid));
            assert(take(b, case, s, mid, to));
        }
    }
}

// A part of a text alone.
proof fn lemma_wide_part(s: Text, a: int, b: int, from: int, to: int)
    requires
        0 <= a <= b <= s.len(),
        0 <= from <= to <= b - a,
    ensures
        wide(s.subrange(a, b), from, to) == wide(s, a + from, a + to),
    decreases to - from,
{
    if from < to {
        assert(s.subrange(a, b)[from] == s[a + from]);
        lemma_wide_part(s, a, b, from + 1, to);
    }
}

proof fn lemma_takes_part(of: Piece, folds: bool, s: Text, a: int, b: int, from: int, to: int)
    requires
        0 <= a <= b <= s.len(),
        0 <= from <= to <= b - a,
    ensures
        takes(of, folds, s.subrange(a, b), from, to) == takes(of, folds, s, a + from, a + to),
{
    let u = s.subrange(a, b);
    assert forall|i: int| 0 <= i < b - a implies #[trigger] u[i] == s[a + i] by {}
    match of {
        Piece::Text(t) => {
            if to == from + t.len() {
                if takes(of, folds, u, from, to) {
                    assert forall|k: int| 0 <= k < t.len() implies alike(
                        case_of(folds),
                        #[trigger] t[k],
                        s[a + from + k],
                    ) by {
                        assert(u[from + k] == s[a + (from + k)]);
                    }
                }
                if takes(of, folds, s, a + from, a + to) {
                    assert forall|k: int| 0 <= k < t.len() implies alike(
                        case_of(folds),
                        #[trigger] t[k],
                        u[from + k],
                    ) by {
                        assert(u[from + k] == s[a + (from + k)]);
                        assert(alike(case_of(folds), t[k], s[a + from + k]));
                    }
                }
            }
        },
        Piece::Of(m) => {
            if from < b - a {
                assert(u[from] == s[a + from]);
            }
        },
        Piece::Wild(run) => {
            lemma_wide_part(s, a, b, from, to);
            if run.but.len() != 0 {
                let (before, after, but) = (run.before, run.after, run.but[0]);
                if takes(of, folds, u, from, to) {
                    let i = choose|i: int|
                        from <= i < to && !held(but, #[trigger] u[i], folds) && (!before && !after
                            ==> u[i] < '\u{80}') && (!before ==> i == from) && (!after ==> to == i
                            + 1);
                    assert(u[i] == s[a + i]);
                    let j = a + i;
                    assert(!held(but, s[j], folds));
                }
                if takes(of, folds, s, a + from, a + to) {
                    let j = choose|j: int|
                        a + from <= j < a + to && !held(but, #[trigger] s[j], folds) && (!before
                            && !after ==> s[j] < '\u{80}') && (!before ==> j == a + from) && (!after
                            ==> a + to == j + 1);
                    let i = j - a;
                    assert(u[i] == s[a + i]);
                    assert(!held(but, u[i], folds));
                }
            }
        },
    }
}

proof fn lemma_row_part(of: Seq<Piece>, folds: bool, s: Text, a: int, b: int, from: int)
    requires
        0 <= a <= b <= s.len(),
        0 <= from <= b - a,
    ensures
        row(of, folds, s.subrange(a, b), from, b - a) == row(of, folds, s, a + from, b),
    decreases of.len(),
{
    let u = s.subrange(a, b);
    reveal_with_fuel(row, 2);
    if of.len() > 0 {
        let more = of.skip(1);
        if row(of, folds, u, from, b - a) {
            let mid = choose|mid: int| #[trigger]
                takes(of[0], folds, u, from, mid) && row(more, folds, u, mid, b - a);
            lemma_takes_part(of[0], folds, s, a, b, from, mid);
            lemma_row_part(more, folds, s, a, b, mid);
            assert(takes(of[0], folds, s, a + from, a + mid));
        }
        if row(of, folds, s, a + from, b) {
            let end = choose|mid: int| #[trigger]
                takes(of[0], folds, s, a + from, mid) && row(more, folds, s, mid, b);
            lemma_row_inside(more, folds, s, end, b);
            let mid = end - a;
            lemma_takes_part(of[0], folds, s, a, b, from, mid);
            lemma_row_part(more, folds, s, a, b, mid);
            assert(takes(of[0], folds, u, from, mid));
        }
    }
}

// A whole glob.
/// A glob as a regular expression.
pub open spec fn glob_bits(p: Text, folds: bool, path: bool) -> Seq<Bit> {
    bits_all(gathered(Seq::empty(), parts(p)->0, folds, path)->0, path)
}

/// A glob that is written is the text of [`glob_bits`], which takes the parts of
/// a text that `fnmatch` finds the glob to be.
pub proof fn lemma_glob(p: Text, folds: bool, path: bool, s: Text)
    requires
        globbed::glob_text(p, folds, path) is Some,
        path ==> slashless(p),
    ensures
        globbed::glob_text(p, folds, path) == Some(row_text(glob_bits(p, folds, path))),
        is_row(glob_bits(p, folds, path)),
        forall|a: int, b: int|
            0 <= a <= b <= s.len() ==> #[trigger] take(
                glob_bits(p, folds, path),
                case_of(folds),
                s,
                a,
                b,
            ) == (fnmatch(p, s.subrange(a, b), folds) && (path ==> no_slash(s, a, b))),
{
    let none = Seq::<Piece>::empty();
    let of = parts(p)->0;
    assert(all_erased(none) =~= Seq::<globbed::Piece>::empty());
    lemma_mirror(none, of, folds, path);
    let all = gathered(none, of, folds, path)->0;
    lemma_parts_read(p, path);
    lemma_gathered_plain(none, of, folds, path);
    lemma_pieces_text(all, folds, path);
    lemma_gathered(none, of, folds, path);
    assert(canon_all(none) + of =~= of);
    assert forall|a: int, b: int| 0 <= a <= b <= s.len() implies #[trigger] take(
        glob_bits(p, folds, path),
        case_of(folds),
        s,
        a,
        b,
    ) == (fnmatch(p, s.subrange(a, b), folds) && (path ==> no_slash(s, a, b))) by {
        let u = s.subrange(a, b);
        lemma_all_take(all, folds, path, s, a, b);
        lemma_row_part(all, folds, s, a, b, 0);
        lemma_row(all, u, 0, folds);
        assert(u.skip(0) =~= u);
        let t = rest(u, 0);
        let x = Seq::<Part>::empty();
        assert(finds(canon_all(all) + x, t, folds) == finds(of + x, t, folds));
        assert(canon_all(all) + x =~= canon_all(all));
        assert(of + x =~= of);
    }
}

} // verus!
