//! A glob without brackets, whose `?` stand next to a `*`: the globs of a module
//! find with it what `fnmatch` finds.
use opentide_semantics::pattern::alike;
use opentide_semantics::text::{Piece as Sign, ascii_lower, fold, glob, pieces, starts};
use opentide_semantics::value::Text;
use opentide_semantics::words::{Case, Wildcards};
use vstd::prelude::*;

use crate::falco::fnmatch::{Part, finds, fnmatch, parts};
use crate::falco::globbed;
use crate::falco::meaning::{case_of, needs_a_regex, odd_escape};

use super::gathered::{
    Piece, Run, added, all_erased, all_written, canon, canon_all, erased, gathered, in_order,
    is_written, lemma_canon_push, lemma_gathered, lemma_mirror, ones, run_if, run_of,
};
use super::rows::{are_good, is_good, lemma_row, rest, row, takes, wide};
use super::shapes::{lemma_gathered_plain, lemma_parts_read};

verus! {

/// Whether a part is a character, a `*` or a `?`.
pub open spec fn is_simple(of: Part) -> bool {
    of is Is || of is Run || of is One
}

/// A part as a module's globs have it.
pub open spec fn sign(of: Part, case: Case) -> Sign {
    match of {
        Part::Is(c) => Sign::Is(fold(case, seq![c])),
        Part::Run => Sign::Run,
        _ => Sign::One,
    }
}

pub open spec fn signs_of(of: Seq<Part>, case: Case) -> Seq<Sign> {
    of.map_values(|one: Part| sign(one, case))
}

proof fn lemma_signs_join(a: Seq<Part>, b: Seq<Part>, case: Case)
    ensures
        signs_of(a + b, case) == signs_of(a, case) + signs_of(b, case),
{
    assert(signs_of(a + b, case) =~= signs_of(a, case) + signs_of(b, case));
}

proof fn lemma_read_signs(p: Text, case: Case)
    requires
        !odd_escape(p),
        parts(p) matches Some(of) && forall|i: int|
            0 <= i < of.len() ==> is_simple(#[trigger] of[i]),
    ensures
        pieces(p, Wildcards::StarMark, case) == signs_of(parts(p)->0, case),
    decreases p.len(),
{
    let of = parts(p)->0;
    if p.len() == 0 {
        assert(signs_of(of, case) =~= Seq::<Sign>::empty());
        return;
    }
    let (one, n): (Part, int) = if p[0] == '*' {
        (Part::Run, 1)
    } else if p[0] == '?' {
        (Part::One, 1)
    } else if p[0] == '\\' {
        (Part::Is(p[1]), 2)
    } else {
        (Part::Is(p[0]), 1)
    };
    assert(of.len() > 0 && of[0] == one && parts(p.skip(n)) is Some && of == seq![one] + parts(
        p.skip(n),
    )->0) by {
        assert(is_simple(of[0]));
        if p[0] == '\\' {
            assert(p.len() >= 2);
        }
    }
    let more = parts(p.skip(n))->0;
    assert forall|i: int| 0 <= i < more.len() implies is_simple(#[trigger] more[i]) by {
        assert(more[i] == of[i + 1]);
        assert(is_simple(of[i + 1]));
    }
    lemma_read_signs(p.skip(n), case);
    assert(signs_of(of, case) =~= seq![sign(one, case)] + signs_of(more, case));
}

// Globs of a module.
proof fn lemma_glob_one(x: Seq<Sign>, t: Text)
    ensures
        glob(t, seq![Sign::One] + x) == (t.len() > 0 && glob(t.skip(1), x)),
{
    let all = seq![Sign::One] + x;
    assert(all[0] == Sign::One);
    assert(all.skip(1) =~= x);
}

proof fn lemma_glob_is(c: char, x: Seq<Sign>, t: Text)
    ensures
        glob(t, seq![Sign::Is(seq![c])] + x) == (t.len() > 0 && t[0] == c && glob(t.skip(1), x)),
{
    let all = seq![Sign::Is(seq![c])] + x;
    assert(all[0] == Sign::Is(seq![c]));
    assert(all.skip(1) =~= x);
    assert(starts(t, seq![c]) == (t.len() > 0 && t[0] == c)) by {
        if t.len() > 0 {
            if t[0] == c {
                assert(t.take(1) =~= seq![c]);
            }
            if t.take(1) == seq![c] {
                assert(t.take(1)[0] == c);
            }
        }
    }
}

proof fn lemma_glob_run(x: Seq<Sign>, t: Text) -> (n: int)
    requires
        glob(t, seq![Sign::Run] + x),
    ensures
        0 <= n <= t.len(),
        glob(t.skip(n), x),
    decreases t.len(),
{
    let all = seq![Sign::Run] + x;
    assert(all[0] == Sign::Run);
    assert(all.skip(1) =~= x);
    if glob(t, x) {
        assert(t.skip(0) =~= t);
        0
    } else {
        assert(glob(t.skip(1), all));
        let n = lemma_glob_run(x, t.skip(1));
        assert(t.skip(1).skip(n) =~= t.skip(n + 1));
        n + 1
    }
}

proof fn lemma_glob_run_back(x: Seq<Sign>, t: Text, n: int)
    requires
        0 <= n <= t.len(),
        glob(t.skip(n), x),
    ensures
        glob(t, seq![Sign::Run] + x),
    decreases n,
{
    let all = seq![Sign::Run] + x;
    assert(all[0] == Sign::Run);
    assert(all.skip(1) =~= x);
    if n == 0 {
        assert(t.skip(0) =~= t);
    } else {
        assert(t.skip(1).skip(n - 1) =~= t.skip(n));
        lemma_glob_run_back(x, t.skip(1), n - 1);
    }
}

/// Whether two patterns take the same, whatever stands behind them.
pub open spec fn alike_signs(a: Seq<Sign>, b: Seq<Sign>) -> bool {
    forall|x: Seq<Sign>, t: Text| #[trigger] glob(t, a + x) == glob(t, b + x)
}

proof fn lemma_signs_behind(a: Seq<Sign>, b: Seq<Sign>, behind: Seq<Sign>)
    requires
        alike_signs(a, b),
    ensures
        alike_signs(a + behind, b + behind),
{
    assert forall|x: Seq<Sign>, t: Text| #[trigger]
        glob(t, a + behind + x) == glob(t, b + behind + x) by {
        assert(a + behind + x =~= a + (behind + x));
        assert(b + behind + x =~= b + (behind + x));
    }
}

proof fn lemma_glob_head(l: Seq<Sign>, r: Seq<Sign>, t: Text)
    requires
        l.len() > 0,
        r.len() > 0,
        l[0] == r[0],
        forall|u: Text|
            #![trigger glob(u, l.skip(1))]
            #![trigger glob(u, r.skip(1))]
            glob(u, l.skip(1)) == glob(u, r.skip(1)),
    ensures
        glob(t, l) == glob(t, r),
    decreases t.len(),
{
    assert(glob(t, l.skip(1)) == glob(t, r.skip(1)));
    match l[0] {
        Sign::Run => {
            if t.len() > 0 {
                lemma_glob_head(l, r, t.skip(1));
            }
        },
        Sign::One => {
            assert(glob(t.skip(1), l.skip(1)) == glob(t.skip(1), r.skip(1)));
        },
        Sign::Is(c) => {
            if starts(t, c) {
                assert(glob(t.skip(c.len() as int), l.skip(1)) == glob(
                    t.skip(c.len() as int),
                    r.skip(1),
                ));
            }
        },
    }
}

proof fn lemma_signs_before(before: Seq<Sign>, a: Seq<Sign>, b: Seq<Sign>)
    requires
        alike_signs(a, b),
    ensures
        alike_signs(before + a, before + b),
    decreases before.len(),
{
    if before.len() == 0 {
        assert(before + a =~= a);
        assert(before + b =~= b);
    } else {
        let more = before.skip(1);
        lemma_signs_before(more, a, b);
        assert forall|x: Seq<Sign>, t: Text| #[trigger]
            glob(t, before + a + x) == glob(t, before + b + x) by {
            let (l, r) = (before + a + x, before + b + x);
            assert(l[0] == before[0] && r[0] == before[0]);
            assert(l.skip(1) =~= more + a + x);
            assert(r.skip(1) =~= more + b + x);
            assert forall|u: Text|
                #![trigger glob(u, l.skip(1))]
                #![trigger glob(u, r.skip(1))]
                glob(u, l.skip(1)) == glob(u, r.skip(1)) by {
                assert(glob(u, more + a + x) == glob(u, more + b + x));
            }
            lemma_glob_head(l, r, t);
        }
    }
}

proof fn lemma_signs_two_runs()
    ensures
        alike_signs(seq![Sign::Run, Sign::Run], seq![Sign::Run]),
{
    let (rr, r) = (seq![Sign::Run, Sign::Run], seq![Sign::Run]);
    assert forall|x: Seq<Sign>, t: Text| #[trigger] glob(t, rr + x) == glob(t, r + x) by {
        let one = r + x;
        assert(rr + x =~= r + one);
        if glob(t, r + one) {
            let n = lemma_glob_run(one, t);
            let m = lemma_glob_run(x, t.skip(n));
            assert(t.skip(n).skip(m) =~= t.skip(n + m));
            lemma_glob_run_back(x, t, n + m);
        }
        if glob(t, one) {
            assert(t.skip(0) =~= t);
            lemma_glob_run_back(one, t, 0);
        }
    }
}

proof fn lemma_signs_one_run()
    ensures
        alike_signs(seq![Sign::One, Sign::Run], seq![Sign::Run, Sign::One]),
{
    let (or, ro) = (seq![Sign::One, Sign::Run], seq![Sign::Run, Sign::One]);
    assert forall|x: Seq<Sign>, t: Text| #[trigger] glob(t, or + x) == glob(t, ro + x) by {
        let run = seq![Sign::Run] + x;
        let one = seq![Sign::One] + x;
        assert(or + x =~= seq![Sign::One] + run);
        assert(ro + x =~= seq![Sign::Run] + one);
        lemma_glob_one(run, t);
        if glob(t, or + x) {
            let u = t.skip(1);
            let n = lemma_glob_run(x, u);
            assert(t.skip(n).skip(1) =~= u.skip(n));
            lemma_glob_one(x, t.skip(n));
            lemma_glob_run_back(one, t, n);
        }
        if glob(t, ro + x) {
            let n = lemma_glob_run(one, t);
            lemma_glob_one(x, t.skip(n));
            assert(t.skip(1).skip(n) =~= t.skip(n).skip(1));
            lemma_glob_run_back(x, t.skip(1), n);
        }
    }
}

proof fn lemma_signs_ones_run(n: nat)
    ensures
        alike_signs(
            signs_of(ones(n), Case::Exact) + seq![Sign::Run],
            seq![Sign::Run] + signs_of(ones(n), Case::Exact),
        ),
    decreases n,
{
    let run = seq![Sign::Run];
    let all = signs_of(ones(n), Case::Exact);
    if n == 0 {
        assert(all + run =~= run + all);
    } else {
        let less = signs_of(ones((n - 1) as nat), Case::Exact);
        assert(all =~= less + seq![Sign::One]);
        assert(all =~= seq![Sign::One] + less) by {
            lemma_ones(n);
            lemma_ones((n - 1) as nat);
        }
        lemma_signs_one_run();
        lemma_signs_before(less, seq![Sign::One, Sign::Run], seq![Sign::Run, Sign::One]);
        lemma_signs_ones_run((n - 1) as nat);
        lemma_signs_behind(less + run, run + less, seq![Sign::One]);
        assert(all + run =~= less + seq![Sign::One, Sign::Run]);
        assert(less + seq![Sign::Run, Sign::One] =~= less + run + seq![Sign::One]);
        assert(run + less + seq![Sign::One] =~= run + all);
    }
}

proof fn lemma_ones(n: nat)
    ensures
        ones(n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] ones(n)[i] == Part::One,
    decreases n,
{
    if n > 0 {
        lemma_ones((n - 1) as nat);
    }
}

// The gathering of a glob of characters, `*` and `?`.
/// Whether pieces have no bracket and one `?` at the most in a run.
pub open spec fn is_weak(of: Piece) -> bool {
    of is Text || (of matches Piece::Wild(run) && run.but.len() == 0 && run.marks <= 1)
}

pub open spec fn all_weak(of: Seq<Piece>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_weak(#[trigger] of[i])
}

proof fn lemma_weak_step(done: Seq<Piece>, one: Part, folds: bool, path: bool)
    requires
        added(done, one, folds, path) is Some,
        all_weak(added(done, one, folds, path)->0),
    ensures
        all_weak(done),
        is_simple(one),
        forall|other: bool| #[trigger]
            added(done, one, other, path) == added(done, one, folds, path),
{
    let more = added(done, one, folds, path)->0;
    let (before, run) = run_of(done);
    let merged = done.len() > 0 && done.last() is Wild;
    assert(is_weak(more[more.len() - 1]));
    if merged {
        assert(done[done.len() - 1] == Piece::Wild(run));
    }
    assert(is_simple(one)) by {
        match one {
            Part::Of(negated, _) => {
                if negated {
                    assert(more.last()->Wild_0.but.len() > 0);
                }
            },
            _ => {},
        }
    }
    assert forall|i: int| 0 <= i < done.len() implies is_weak(#[trigger] done[i]) by {
        if i < more.len() && more[i] == done[i] {
            assert(is_weak(more[i]));
        } else {
            assert(i == done.len() - 1);
        }
    }
}

proof fn lemma_weak(done: Seq<Piece>, of: Seq<Part>, folds: bool, other: bool, path: bool)
    requires
        gathered(done, of, folds, path) is Some,
        all_weak(gathered(done, of, folds, path)->0),
    ensures
        all_weak(done),
        forall|i: int| 0 <= i < of.len() ==> is_simple(#[trigger] of[i]),
        gathered(done, of, other, path) == gathered(done, of, folds, path),
    decreases of.len(),
{
    if of.len() > 0 {
        let more = added(done, of[0], folds, path)->0;
        let tail = of.skip(1);
        lemma_weak(more, tail, folds, other, path);
        lemma_weak_step(done, of[0], folds, path);
        assert(added(done, of[0], other, path) == added(done, of[0], folds, path));
        assert forall|i: int| 0 <= i < of.len() implies is_simple(#[trigger] of[i]) by {
            if i > 0 {
                assert(of[i] == tail[i - 1]);
            }
        }
    }
}

/// One part more keeps what is taken.
proof fn lemma_sign_step(done: Seq<Piece>, one: Part, case: Case)
    requires
        added(done, one, false, false) is Some,
        all_weak(added(done, one, false, false)->0),
        all_weak(done),
        in_order(done),
        is_simple(one),
    ensures
        in_order(added(done, one, false, false)->0),
        alike_signs(
            signs_of(canon_all(added(done, one, false, false)->0), case),
            signs_of(canon_all(done) + seq![one], case),
        ),
{
    let more = added(done, one, false, false)->0;
    let (before, run) = run_of(done);
    let merged = done.len() > 0 && done.last() is Wild;
    if merged {
        assert(done[done.len() - 1] == Piece::Wild(run));
        assert(is_weak(done[done.len() - 1]));
        assert(done =~= before.push(Piece::Wild(run)));
        lemma_canon_push(before, Piece::Wild(run));
    } else {
        assert(canon_all(before) + canon(Piece::Wild(run)) =~= canon_all(before)) by {
            assert(ones(0) =~= Seq::<Part>::empty());
        }
    }
    assert(run.but.len() == 0 && !run.after) by {
        if merged {
            assert(done[done.len() - 1] == Piece::Wild(run));
        }
    }
    assert(in_order(more)) by {
        assert forall|i: int| 0 <= i < more.len() implies (#[trigger] more[i] matches Piece::Wild(w)
            ==> w.but.len() == 0 ==> !w.after) by {
            if i < done.len() && more[i] == done[i] {
            }
        }
    }
    let was = canon(Piece::Wild(run));
    let exact = canon_all(done) + seq![one];
    if one is Run {
        let next = Run { before: true, ..run };
        lemma_canon_push(before, Piece::Wild(next));
        let is = canon(Piece::Wild(next));
        let runs = seq![Part::Run];
        let (r, o) = (seq![Sign::Run], signs_of(ones(run.marks), case));
        assert(signs_of(ones(run.marks), case) =~= signs_of(ones(run.marks), Case::Exact)) by {
            lemma_ones(run.marks);
        }
        assert(signs_of(runs, case) =~= r);
        lemma_signs_join(runs, ones(run.marks), case);
        assert(is =~= runs + ones(run.marks));
        lemma_signs_ones_run(run.marks);
        lemma_signs_two_runs();
        assert(alike_signs(r + o, signs_of(was + runs, case))) by {
            lemma_signs_join(was, runs, case);
            if run.before {
                lemma_signs_join(runs, ones(run.marks), case);
                assert(signs_of(was, case) == r + o);
                lemma_signs_before(r, o + r, r + o);
                lemma_signs_behind(seq![Sign::Run, Sign::Run], r, o);
                assert(signs_of(was + runs, case) =~= r + (o + r));
                assert(r + (r + o) =~= seq![Sign::Run, Sign::Run] + o);
            } else {
                assert(was =~= ones(run.marks));
                assert(signs_of(was + runs, case) =~= o + r);
            }
        }
        lemma_signs_before(signs_of(canon_all(before), case), r + o, signs_of(was + runs, case));
        lemma_signs_join(canon_all(before), is, case);
        assert(canon_all(before) + (was + runs) =~= exact);
        lemma_signs_join(canon_all(before), was + runs, case);
        assert(canon_all(more) == canon_all(before) + is);
    } else {
        if one is One {
            let next = Run { marks: run.marks + 1, ..run };
            lemma_canon_push(before, Piece::Wild(next));
            assert(ones(next.marks) =~= ones(run.marks).push(Part::One));
            assert(canon_all(more) =~= exact);
        } else {
            let c = one->Is_0;
            if done.len() > 0 && done.last() is Text {
                let t = done.last()->Text_0;
                let head = done.drop_last();
                assert(done =~= head.push(Piece::Text(t)));
                lemma_canon_push(head, Piece::Text(t));
                lemma_canon_push(head, Piece::Text(t.push(c)));
                assert(canon(Piece::Text(t.push(c))) =~= canon(Piece::Text(t)) + seq![one]);
            } else {
                lemma_canon_push(done, Piece::Text(seq![c]));
                assert(canon(Piece::Text(seq![c])) =~= seq![one]);
            }
            assert(canon_all(more) =~= exact);
        }
    }
}

proof fn lemma_sign_gathered(done: Seq<Piece>, of: Seq<Part>, case: Case)
    requires
        gathered(done, of, false, false) is Some,
        all_weak(gathered(done, of, false, false)->0),
        in_order(done),
    ensures
        alike_signs(
            signs_of(canon_all(gathered(done, of, false, false)->0), case),
            signs_of(canon_all(done) + of, case),
        ),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(canon_all(done) + of =~= canon_all(done));
    } else {
        let more = added(done, of[0], false, false)->0;
        let tail = of.skip(1);
        let all = gathered(more, tail, false, false)->0;
        lemma_weak(more, tail, false, false, false);
        lemma_weak_step(done, of[0], false, false);
        lemma_sign_step(done, of[0], case);
        lemma_sign_gathered(more, tail, case);
        let (a, b) = (
            signs_of(canon_all(more), case),
            signs_of(canon_all(done) + seq![of[0]], case),
        );
        lemma_signs_behind(a, b, signs_of(tail, case));
        lemma_signs_join(canon_all(more), tail, case);
        lemma_signs_join(canon_all(done) + seq![of[0]], tail, case);
        assert(canon_all(done) + seq![of[0]] + tail =~= canon_all(done) + of);
    }
}

// The pieces over characters.
/// Whether a piece is one a module's globs read as `fnmatch` does.
pub open spec fn is_alike(of: Piece) -> bool {
    is_weak(of) && (of matches Piece::Wild(run) ==> run.marks == 1 ==> run.before)
}

proof fn lemma_fold_one(case: Case, c: char)
    requires
        case is Exact || case is Ascii,
    ensures
        fold(case, seq![c]) == seq![
            if case is Ascii {
                ascii_lower(c)
            } else {
                c
            },
        ],
{
    assert(fold(case, seq![c]) =~= seq![
        if case is Ascii {
            ascii_lower(c)
        } else {
            c
        },
    ]);
}

proof fn lemma_sign_text(t: Text, x: Seq<Sign>, s: Text, from: int, case: Case)
    requires
        case is Exact || case is Ascii,
        0 <= from <= s.len(),
    ensures
        glob(fold(case, s).skip(from), signs_of(t.map_values(|c: char| Part::Is(c)), case) + x) == (
        from + t.len() <= s.len() && (forall|k: int|
            0 <= k < t.len() ==> alike(case, #[trigger] t[k], s[from + k])) && glob(
            fold(case, s).skip(from + t.len()),
            x,
        )),
    decreases t.len(),
{
    let all = signs_of(t.map_values(|c: char| Part::Is(c)), case);
    let u = fold(case, s);
    assert(u.len() == s.len());
    if t.len() == 0 {
        assert(all + x =~= x);
    } else {
        let less = t.skip(1);
        let more = signs_of(less.map_values(|c: char| Part::Is(c)), case) + x;
        let c = fold(case, seq![t[0]])[0];
        lemma_fold_one(case, t[0]);
        assert(all + x =~= seq![Sign::Is(seq![c])] + more);
        lemma_glob_is(c, more, u.skip(from));
        assert forall|k: int| 0 <= k < less.len() implies #[trigger] less[k] == t[k + 1] by {}
        if from < s.len() {
            assert(u.skip(from).skip(1) =~= u.skip(from + 1));
            assert((u.skip(from)[0] == c) == alike(case, t[0], s[from]));
            lemma_sign_text(less, x, s, from + 1, case);
            if from + t.len() <= s.len() {
                if alike(case, t[0], s[from]) && forall|k: int|
                    0 <= k < less.len() ==> alike(case, #[trigger] less[k], s[from + 1 + k]) {
                    assert forall|k: int| 0 <= k < t.len() implies alike(
                        case,
                        #[trigger] t[k],
                        s[from + k],
                    ) by {
                        if k > 0 {
                            assert(less[k - 1] == t[k]);
                        }
                    }
                }
                if forall|k: int| 0 <= k < t.len() ==> alike(case, #[trigger] t[k], s[from + k]) {
                    assert forall|k: int| 0 <= k < less.len() implies alike(
                        case,
                        #[trigger] less[k],
                        s[from + 1 + k],
                    ) by {
                        assert(alike(case, t[k + 1], s[from + (k + 1)]));
                    }
                    assert(alike(case, t[0], s[from + 0]));
                }
            }
        }
    }
}

proof fn lemma_wide_least(s: Text, from: int, to: int)
    requires
        0 <= from <= to <= s.len(),
    ensures
        wide(s, from, to) >= to - from,
        from == to ==> wide(s, from, to) == 0,
    decreases to - from,
{
    if from < to {
        lemma_wide_least(s, from + 1, to);
    }
}

proof fn lemma_sign_row(of: Seq<Piece>, folds: bool, s: Text, from: int)
    requires
        are_good(of),
        forall|i: int| 0 <= i < of.len() ==> is_alike(#[trigger] of[i]),
        0 <= from <= s.len(),
    ensures
        glob(fold(case_of(folds), s).skip(from), signs_of(canon_all(of), case_of(folds))) == row(
            of,
            folds,
            s,
            from,
            s.len() as int,
        ),
    decreases of.len(),
{
    let case = case_of(folds);
    let u = fold(case, s);
    let t = u.skip(from);
    assert(u.len() == s.len());
    reveal_with_fuel(row, 2);
    if of.len() == 0 {
        assert(signs_of(canon_all(of), case) =~= Seq::<Sign>::empty());
    } else {
        let (one, more) = (of[0], of.skip(1));
        let x = signs_of(canon_all(more), case);
        lemma_signs_join(canon(one), canon_all(more), case);
        assert forall|i: int| 0 <= i < more.len() implies is_good(#[trigger] more[i]) && is_alike(
            more[i],
        ) by {
            assert(more[i] == of[i + 1]);
        }
        assert forall|i: int| 0 < i < more.len() && more[i - 1] is Wild implies !(
        #[trigger] more[i] is Wild) by {
            assert(more[i] == of[i + 1]);
            assert(more[i - 1] == of[i]);
        }
        assert(is_good(of[0]) && is_alike(of[0]));
        let whole = glob(t, signs_of(canon(one), case) + x);
        let end = s.len() as int;
        match one {
            Piece::Text(text) => {
                lemma_sign_text(text, x, s, from, case);
                if from + text.len() <= s.len() {
                    lemma_sign_row(more, folds, s, from + text.len());
                }
                if whole {
                    assert(takes(of[0], folds, s, from, from + text.len()));
                }
                if row(of, folds, s, from, end) {
                    let mid = choose|mid: int| #[trigger]
                        takes(of[0], folds, s, from, mid) && row(more, folds, s, mid, end);
                    assert(mid == from + text.len());
                }
            },
            Piece::Of(_) => {},
            Piece::Wild(run) => {
                let runs = signs_of(run_if(run.before), case);
                let marks = signs_of(ones(run.marks), case);
                lemma_ones(run.marks);
                lemma_signs_join(run_if(run.before), ones(run.marks), case);
                assert(signs_of(canon(one), case) + x =~= runs + (marks + x));
                if run.marks == 0 {
                    assert(run.before);
                    assert(marks + x =~= x);
                    assert(runs =~= seq![Sign::Run]);
                    if whole {
                        let n = lemma_glob_run(x, t);
                        assert(t.skip(n) =~= u.skip(from + n));
                        lemma_sign_row(more, folds, s, from + n);
                        lemma_wide_least(s, from, from + n);
                        assert(takes(of[0], folds, s, from, from + n));
                    }
                    if row(of, folds, s, from, end) {
                        let mid = choose|mid: int| #[trigger]
                            takes(of[0], folds, s, from, mid) && row(more, folds, s, mid, end);
                        lemma_sign_row(more, folds, s, mid);
                        assert(t.skip(mid - from) =~= u.skip(mid));
                        lemma_glob_run_back(x, t, mid - from);
                    }
                } else {
                    assert(run.marks == 1 && run.before);
                    assert(marks =~= seq![Sign::One]);
                    assert(runs =~= seq![Sign::Run]);
                    if whole {
                        let n = lemma_glob_run(marks + x, t);
                        lemma_glob_one(x, t.skip(n));
                        let mid = from + n + 1;
                        assert(t.skip(n).skip(1) =~= u.skip(mid));
                        lemma_sign_row(more, folds, s, mid);
                        lemma_wide_least(s, from, mid);
                        assert(takes(of[0], folds, s, from, mid));
                    }
                    if row(of, folds, s, from, end) {
                        let mid = choose|mid: int| #[trigger]
                            takes(of[0], folds, s, from, mid) && row(more, folds, s, mid, end);
                        lemma_sign_row(more, folds, s, mid);
                        lemma_wide_least(s, from, mid);
                        let n = mid - from - 1;
                        assert(t.skip(n).skip(1) =~= u.skip(mid));
                        lemma_glob_one(x, t.skip(n));
                        lemma_glob_run_back(marks + x, t, n);
                    }
                }
            },
        }
    }
}

// The whole.
pub proof fn lemma_plain(p: Text, folds: bool, s: Text)
    requires
        !needs_a_regex(p),
    ensures
        glob(fold(case_of(folds), s), pieces(p, Wildcards::StarMark, case_of(folds))) == fnmatch(
            p,
            s,
            folds,
        ),
{
    let case = case_of(folds);
    let none = Seq::<Piece>::empty();
    assert(all_erased(none) =~= Seq::<globbed::Piece>::empty());
    let of = parts(p)->0;
    lemma_mirror(none, of, false, false);
    let all = gathered(none, of, false, false)->0;
    let erase = all_erased(all);
    assert(!globbed::some_beyond(erase));
    lemma_parts_read(p, false);
    lemma_gathered_plain(none, of, false, false);
    assert forall|i: int| 0 <= i < all.len() implies is_alike(#[trigger] all[i]) by {
        assert(erase[i] == erased(all[i]));
        assert(!globbed::is_beyond(erase[i]));
    }
    assert forall|i: int| 0 <= i < all.len() implies is_written(#[trigger] all[i]) by {
        assert(is_alike(all[i]));
    }
    assert forall|i: int| 0 <= i < all.len() implies is_weak(#[trigger] all[i]) by {
        assert(is_alike(all[i]));
    }
    lemma_weak(none, of, false, folds, false);
    lemma_read_signs(p, case);
    lemma_gathered(none, of, folds, false);
    assert(canon_all(none) + of =~= of);
    lemma_row(all, s, 0, folds);
    assert(s.skip(0) =~= s);
    let x = Seq::<Part>::empty();
    assert(finds(canon_all(all) + x, rest(s, 0), folds) == finds(of + x, rest(s, 0), folds));
    assert(canon_all(all) + x =~= canon_all(all));
    assert(of + x =~= of);
    lemma_sign_gathered(none, of, case);
    let y = Seq::<Sign>::empty();
    let u = fold(case, s);
    assert(glob(u, signs_of(canon_all(all), case) + y) == glob(u, signs_of(of, case) + y));
    assert(signs_of(canon_all(all), case) + y =~= signs_of(canon_all(all), case));
    assert(signs_of(of, case) + y =~= signs_of(of, case));
    lemma_sign_row(all, folds, s, 0);
    assert(u.skip(0) =~= u);
}

} // verus!
