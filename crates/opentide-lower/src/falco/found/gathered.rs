//! The pieces of a glob with the members of their brackets, and that their
//! parts, put back in one row, find what the parts of the glob find.
use opentide_semantics::value::Text;
use vstd::prelude::*;
use vstd::utf8::encode_utf8;

use crate::falco::fnmatch::{Member, Part, class_end, finds, members, parts, ranged};
use crate::falco::globbed;

verus! {

/// A piece, as [`globbed::Piece`] has it, with members for their texts.
pub ghost enum Piece {
    Text(Text),
    Of(Seq<Member>),
    Wild(Run),
}

/// A run of wildcards.
pub ghost struct Run {
    pub before: bool,
    pub after: bool,
    pub marks: nat,
    pub but: Seq<Seq<Member>>,
}

pub open spec fn erased_run(of: Run) -> globbed::Run {
    globbed::Run {
        before: of.before,
        after: of.after,
        marks: of.marks,
        but: of.but.map_values(|m: Seq<Member>| globbed::members_text(m)),
    }
}

pub open spec fn erased(of: Piece) -> globbed::Piece {
    match of {
        Piece::Text(t) => globbed::Piece::Text(t),
        Piece::Of(m) => globbed::Piece::Of(globbed::members_text(m)),
        Piece::Wild(run) => globbed::Piece::Wild(erased_run(run)),
    }
}

pub open spec fn all_erased(of: Seq<Piece>) -> Seq<globbed::Piece> {
    of.map_values(|one: Piece| erased(one))
}

pub open spec fn run_of(done: Seq<Piece>) -> (Seq<Piece>, Run) {
    if done.len() > 0 && done.last() is Wild {
        (done.drop_last(), done.last()->Wild_0)
    } else {
        (done, Run { before: false, after: false, marks: 0, but: Seq::empty() })
    }
}

/// [`globbed::added`], with members.
pub open spec fn added(done: Seq<Piece>, one: Part, folds: bool, path: bool) -> Option<Seq<Piece>> {
    let (before, run) = run_of(done);
    match one {
        Part::Is(c) => Some(
            if done.len() > 0 && done.last() is Text {
                done.drop_last().push(Piece::Text(done.last()->Text_0.push(c)))
            } else {
                done.push(Piece::Text(seq![c]))
            },
        ),
        Part::Run => Some(
            before.push(
                Piece::Wild(
                    if run.but.len() == 0 {
                        Run { before: true, ..run }
                    } else {
                        Run { after: true, ..run }
                    },
                ),
            ),
        ),
        Part::One => Some(before.push(Piece::Wild(Run { marks: run.marks + 1, ..run }))),
        Part::Of(negated, members) => if globbed::unwritten(members, negated, folds, path) {
            None
        } else if negated {
            Some(before.push(Piece::Wild(Run { but: run.but.push(members), ..run })))
        } else {
            Some(done.push(Piece::Of(members)))
        },
        Part::Dangling(_) => None,
    }
}

pub open spec fn gathered(done: Seq<Piece>, of: Seq<Part>, folds: bool, path: bool) -> Option<
    Seq<Piece>,
>
    decreases of.len(),
{
    if of.len() == 0 {
        Some(done)
    } else {
        match added(done, of[0], folds, path) {
            Some(done) => gathered(done, of.skip(1), folds, path),
            None => None,
        }
    }
}

proof fn lemma_mirror_step(done: Seq<Piece>, one: Part, folds: bool, path: bool)
    ensures
        match added(done, one, folds, path) {
            Some(more) => globbed::added(all_erased(done), one, folds, path) == Some(
                all_erased(more),
            ),
            None => globbed::added(all_erased(done), one, folds, path) is None,
        },
{
    let e = all_erased(done);
    let (before, run) = run_of(done);
    if done.len() > 0 {
        assert(e.last() == erased(done.last()));
        assert(e.drop_last() =~= all_erased(done.drop_last()));
    }
    assert(globbed::run_of(e).0 =~= all_erased(before));
    assert(erased_run(run).but =~= globbed::run_of(e).1.but);
    assert(globbed::run_of(e).1 == erased_run(run));
    assert forall|p: Piece| #[trigger]
        all_erased(before.push(p)) =~= all_erased(before).push(erased(p)) by {}
    assert forall|p: Piece| #[trigger]
        all_erased(done.push(p)) =~= all_erased(done).push(erased(p)) by {}
    assert forall|p: Piece| #[trigger]
        all_erased(done.drop_last().push(p)) =~= all_erased(done.drop_last()).push(erased(p)) by {}
    match one {
        Part::Run => {
            let next = if run.but.len() == 0 {
                Run { before: true, ..run }
            } else {
                Run { after: true, ..run }
            };
            assert(erased_run(next).but == erased_run(run).but);
        },
        Part::One => {
            let next = Run { marks: run.marks + 1, ..run };
            assert(erased_run(next).but == erased_run(run).but);
        },
        Part::Of(negated, members) => {
            let next = Run { but: run.but.push(members), ..run };
            assert(erased_run(next).but =~= erased_run(run).but.push(
                globbed::members_text(members),
            ));
        },
        _ => {},
    }
}

/// The pieces with members are the pieces.
pub proof fn lemma_mirror(done: Seq<Piece>, of: Seq<Part>, folds: bool, path: bool)
    ensures
        match gathered(done, of, folds, path) {
            Some(all) => globbed::gathered(all_erased(done), of, folds, path) == Some(
                all_erased(all),
            ),
            None => globbed::gathered(all_erased(done), of, folds, path) is None,
        },
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_mirror_step(done, of[0], folds, path);
        if let Some(more) = added(done, of[0], folds, path) {
            lemma_mirror(more, of.skip(1), folds, path);
        }
    }
}

// The parts of pieces.
/// So many `?`.
pub open spec fn ones(n: nat) -> Seq<Part>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        ones((n - 1) as nat).push(Part::One)
    }
}

pub open spec fn run_if(there: bool) -> Seq<Part> {
    if there {
        seq![Part::Run]
    } else {
        Seq::empty()
    }
}

/// The parts of a piece, its wildcards in one order.
pub open spec fn canon(of: Piece) -> Seq<Part> {
    match of {
        Piece::Text(t) => t.map_values(|c: char| Part::Is(c)),
        Piece::Of(m) => seq![Part::Of(false, m)],
        Piece::Wild(run) => if run.but.len() == 0 {
            run_if(run.before) + ones(run.marks)
        } else {
            run_if(run.before) + seq![Part::Of(true, run.but[0])] + run_if(run.after)
        },
    }
}

pub open spec fn canon_all(of: Seq<Piece>) -> Seq<Part>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        canon(of[0]) + canon_all(of.skip(1))
    }
}

pub proof fn lemma_canon_push(done: Seq<Piece>, one: Piece)
    ensures
        canon_all(done.push(one)) == canon_all(done) + canon(one),
    decreases done.len(),
{
    let all = done.push(one);
    if done.len() == 0 {
        assert(all.skip(1) =~= Seq::<Piece>::empty());
        assert(canon_all(all.skip(1)) =~= Seq::<Part>::empty());
        assert(canon_all(all) =~= canon(one));
        assert(canon_all(done) + canon(one) =~= canon(one));
    } else {
        assert(all.skip(1) =~= done.skip(1).push(one));
        lemma_canon_push(done.skip(1), one);
        assert(canon_all(all) =~= canon_all(done) + canon(one));
    }
}

/// Whether a run is written.
pub open spec fn is_written(of: Piece) -> bool {
    of matches Piece::Wild(run) ==> (run.but.len() == 0 && run.marks <= globbed::max_marks()) || (
    run.but.len() == 1 && run.marks == 0)
}

pub open spec fn all_written(of: Seq<Piece>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_written(#[trigger] of[i])
}

// Rows of parts that find the same.
/// Whether two rows of parts find the same, whatever stands behind them.
pub open spec fn same(a: Seq<Part>, b: Seq<Part>, folds: bool) -> bool {
    forall|x: Seq<Part>, t: Seq<u8>| #[trigger] finds(a + x, t, folds) == finds(b + x, t, folds)
}

pub proof fn lemma_same_behind(a: Seq<Part>, b: Seq<Part>, behind: Seq<Part>, folds: bool)
    requires
        same(a, b, folds),
    ensures
        same(a + behind, b + behind, folds),
{
    assert forall|x: Seq<Part>, t: Seq<u8>| #[trigger]
        finds(a + behind + x, t, folds) == finds(b + behind + x, t, folds) by {
        assert(a + behind + x =~= a + (behind + x));
        assert(b + behind + x =~= b + (behind + x));
    }
}

/// Two rows with one head, whose rests find the same, find the same.
proof fn lemma_head(l: Seq<Part>, r: Seq<Part>, t: Seq<u8>, folds: bool)
    requires
        l.len() > 0,
        r.len() > 0,
        l[0] == r[0],
        forall|u: Seq<u8>|
            #![trigger finds(l.skip(1), u, folds)]
            #![trigger finds(r.skip(1), u, folds)]
            finds(l.skip(1), u, folds) == finds(r.skip(1), u, folds),
    ensures
        finds(l, t, folds) == finds(r, t, folds),
{
    assert forall|k: int| 0 <= k <= t.len() implies finds(l.skip(1), #[trigger] t.skip(k), folds)
        == finds(r.skip(1), t.skip(k), folds) by {}
    if t.len() > 0 {
        assert(finds(l.skip(1), t.skip(1), folds) == finds(r.skip(1), t.skip(1), folds));
    }
    if l[0] is Is {
        let k = encode_utf8(seq![l[0]->Is_0]).len();
        if k <= t.len() {
            assert(finds(l.skip(1), t.skip(k as int), folds) == finds(
                r.skip(1),
                t.skip(k as int),
                folds,
            ));
        }
    }
    if l[0] is Run {
        if finds(l, t, folds) {
            let n = choose|n: int|
                0 <= n <= t.len() && finds(l.skip(1), #[trigger] t.skip(n), folds);
            assert(finds(l.skip(1), t.skip(n), folds));
            assert(finds(r.skip(1), t.skip(n), folds));
        }
        if finds(r, t, folds) {
            let n = choose|n: int|
                0 <= n <= t.len() && finds(r.skip(1), #[trigger] t.skip(n), folds);
            assert(finds(r.skip(1), t.skip(n), folds));
            assert(finds(l.skip(1), t.skip(n), folds));
        }
    }
}

/// Two rows that find the same find it behind any other.
pub proof fn lemma_same_before(before: Seq<Part>, a: Seq<Part>, b: Seq<Part>, folds: bool)
    requires
        same(a, b, folds),
    ensures
        same(before + a, before + b, folds),
    decreases before.len(),
{
    if before.len() == 0 {
        assert(before + a =~= a);
        assert(before + b =~= b);
    } else {
        let rest = before.skip(1);
        lemma_same_before(rest, a, b, folds);
        assert forall|x: Seq<Part>, t: Seq<u8>| #[trigger]
            finds(before + a + x, t, folds) == finds(before + b + x, t, folds) by {
            let (l, r) = (before + a + x, before + b + x);
            assert(l[0] == before[0] && r[0] == before[0]);
            assert(l.skip(1) =~= rest + a + x);
            assert(r.skip(1) =~= rest + b + x);
            assert forall|u: Seq<u8>|
                #![trigger finds(l.skip(1), u, folds)]
                #![trigger finds(r.skip(1), u, folds)]
                finds(l.skip(1), u, folds) == finds(r.skip(1), u, folds) by {
                assert(finds(rest + a + x, u, folds) == finds(rest + b + x, u, folds));
            }
            lemma_head(l, r, t, folds);
        }
    }
}

/// Two `*` are one.
proof fn lemma_two_runs(folds: bool)
    ensures
        same(seq![Part::Run, Part::Run], seq![Part::Run], folds),
{
    let (rr, r) = (seq![Part::Run, Part::Run], seq![Part::Run]);
    assert forall|x: Seq<Part>, t: Seq<u8>| #[trigger]
        finds(rr + x, t, folds) == finds(r + x, t, folds) by {
        let one = r + x;
        let two = rr + x;
        assert(two[0] == Part::Run);
        assert(two.skip(1) =~= one);
        assert(one[0] == Part::Run);
        assert(one.skip(1) =~= x);
        if finds(two, t, folds) {
            let n = choose|n: int| 0 <= n <= t.len() && finds(one, #[trigger] t.skip(n), folds);
            let m = choose|m: int|
                0 <= m <= t.skip(n).len() && finds(x, #[trigger] t.skip(n).skip(m), folds);
            assert(t.skip(n).skip(m) =~= t.skip(n + m));
            assert(finds(x, t.skip(n + m), folds));
        }
        if finds(one, t, folds) {
            assert(t.skip(0) =~= t);
        }
    }
}

/// A `?` before a `*` is one behind it.
proof fn lemma_one_run(folds: bool)
    ensures
        same(seq![Part::One, Part::Run], seq![Part::Run, Part::One], folds),
{
    let (or, ro) = (seq![Part::One, Part::Run], seq![Part::Run, Part::One]);
    assert forall|x: Seq<Part>, t: Seq<u8>| #[trigger]
        finds(or + x, t, folds) == finds(ro + x, t, folds) by {
        let (a, b) = (or + x, ro + x);
        let (run, one) = (seq![Part::Run] + x, seq![Part::One] + x);
        assert(a[0] == Part::One && a.skip(1) =~= run);
        assert(b[0] == Part::Run && b.skip(1) =~= one);
        assert(run[0] == Part::Run && run.skip(1) =~= x);
        assert(one[0] == Part::One && one.skip(1) =~= x);
        if finds(a, t, folds) {
            let u = t.skip(1);
            assert(t.len() > 0 && finds(run, u, folds));
            let n = choose|n: int| 0 <= n <= u.len() && finds(x, #[trigger] u.skip(n), folds);
            assert(t.skip(n).skip(1) =~= u.skip(n));
            assert(finds(one, t.skip(n), folds));
        }
        if finds(b, t, folds) {
            let n = choose|n: int| 0 <= n <= t.len() && finds(one, #[trigger] t.skip(n), folds);
            assert(t.skip(1).skip(n) =~= t.skip(n).skip(1));
            assert(finds(run, t.skip(1), folds));
        }
    }
}

/// So many `?` before a `*` are as many behind it.
proof fn lemma_ones_run(n: nat, folds: bool)
    ensures
        same(ones(n) + seq![Part::Run], seq![Part::Run] + ones(n), folds),
    decreases n,
{
    let run = seq![Part::Run];
    if n == 0 {
        assert(ones(n) + run =~= run + ones(n));
    } else {
        let less = ones((n - 1) as nat);
        // `less ? *` is `less * ?`, and that is `* less ?`.
        lemma_one_run(folds);
        lemma_same_before(less, seq![Part::One, Part::Run], seq![Part::Run, Part::One], folds);
        lemma_ones_run((n - 1) as nat, folds);
        lemma_same_behind(less + run, run + less, seq![Part::One], folds);
        assert(ones(n) + run =~= less + seq![Part::One, Part::Run]);
        assert(less + seq![Part::Run, Part::One] =~= less + run + seq![Part::One]);
        assert(run + less + seq![Part::One] =~= run + ones(n));
    }
}

proof fn lemma_in_order(done: Seq<Piece>, one: Part, folds: bool, path: bool)
    requires
        in_order(done),
        added(done, one, folds, path) is Some,
    ensures
        in_order(added(done, one, folds, path)->0),
{
    let more = added(done, one, folds, path)->0;
    let (before, run) = run_of(done);
    if done.len() > 0 && done.last() is Wild {
        assert(done[done.len() - 1] == Piece::Wild(run));
    }
    assert forall|i: int| 0 <= i < more.len() implies (#[trigger] more[i] matches Piece::Wild(w)
        ==> w.but.len() == 0 ==> !w.after) by {
        if i < done.len() && more[i] == done[i] {
        }
    }
}

/// One part more keeps what is found, where the pieces are still written.
proof fn lemma_added(done: Seq<Piece>, one: Part, folds: bool, path: bool)
    requires
        in_order(done),
        added(done, one, folds, path) is Some,
        all_written(added(done, one, folds, path)->0),
    ensures
        all_written(done),
        same(canon_all(added(done, one, folds, path)->0), canon_all(done) + seq![one], folds),
{
    let more = added(done, one, folds, path)->0;
    let (before, run) = run_of(done);
    let merged = done.len() > 0 && done.last() is Wild;
    // Every piece but the last stays as it is.
    assert forall|i: int| 0 <= i < done.len() implies is_written(#[trigger] done[i]) by {
        if i < done.len() - 1 {
            assert(more[i] == done[i]);
        } else {
            match one {
                Part::Is(_) => {
                    if !(done.last() is Text) {
                        assert(more[i] == done[i]);
                    }
                },
                Part::Of(negated, _) => {
                    if !negated || !merged {
                        assert(more[i] == done[i]);
                    } else {
                        assert(is_written(more[i]));
                    }
                },
                _ => {
                    if !merged {
                        assert(more[i] == done[i]);
                    } else {
                        assert(is_written(more[i]));
                    }
                },
            }
        }
    }
    if merged {
        assert(done =~= before.push(Piece::Wild(run)));
        lemma_canon_push(before, Piece::Wild(run));
    } else {
        assert(canon_all(before) + canon(Piece::Wild(run)) =~= canon_all(before)) by {
            assert(ones(0) =~= Seq::<Part>::empty());
        }
    }
    let was = canon(Piece::Wild(run));
    assert(canon_all(done) == canon_all(before) + was);
    let exact = canon_all(done) + seq![one];
    match one {
        Part::Is(c) => {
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
        },
        Part::Run => {
            let next = if run.but.len() == 0 {
                Run { before: true, ..run }
            } else {
                Run { after: true, ..run }
            };
            lemma_canon_push(before, Piece::Wild(next));
            assert(is_written(more[before.len() as int]));
            let is = canon(Piece::Wild(next));
            let runs = seq![Part::Run];
            lemma_two_runs(folds);
            assert(same(is, was + runs, folds)) by {
                if run.but.len() == 0 {
                    lemma_ones_run(run.marks, folds);
                    if run.before {
                        // `* ??? *` is `* * ???`, which is `* ???`.
                        lemma_same_before(
                            runs,
                            ones(run.marks) + runs,
                            runs + ones(run.marks),
                            folds,
                        );
                        lemma_same_behind(seq![Part::Run, Part::Run], runs, ones(run.marks), folds);
                        assert(was + runs =~= runs + (ones(run.marks) + runs));
                        assert(runs + (runs + ones(run.marks)) =~= seq![Part::Run, Part::Run]
                            + ones(run.marks));
                        assert(is =~= runs + ones(run.marks));
                    } else {
                        assert(was + runs =~= ones(run.marks) + runs);
                        assert(is =~= runs + ones(run.marks));
                    }
                } else {
                    let head = run_if(run.before) + seq![Part::Of(true, run.but[0])];
                    assert(is =~= head + runs);
                    if run.after {
                        lemma_same_before(head, seq![Part::Run, Part::Run], runs, folds);
                        assert(was + runs =~= head + seq![Part::Run, Part::Run]);
                    } else {
                        assert(was + runs =~= is);
                    }
                }
            }
            lemma_same_before(canon_all(before), is, was + runs, folds);
            assert(canon_all(before) + (was + runs) =~= exact);
        },
        Part::One => {
            let next = Run { marks: run.marks + 1, ..run };
            assert(is_written(more[before.len() as int]));
            lemma_canon_push(before, Piece::Wild(next));
            assert(ones(next.marks) =~= ones(run.marks).push(Part::One));
            assert(canon_all(more) =~= exact);
        },
        Part::Of(negated, members) => {
            if negated {
                let next = Run { but: run.but.push(members), ..run };
                assert(is_written(more[before.len() as int]));
                lemma_canon_push(before, Piece::Wild(next));
                assert(ones(0) =~= Seq::<Part>::empty());
                assert(run.but.len() == 0 && !run.after) by {
                    if merged {
                        assert(done[done.len() - 1] == Piece::Wild(run));
                    }
                }
                assert(canon_all(more) =~= exact);
            } else {
                lemma_canon_push(done, Piece::Of(members));
                assert(canon_all(more) =~= exact);
            }
        },
        Part::Dangling(_) => {},
    }
}

/// Only a run with a negated bracket has a `*` behind one.
pub open spec fn in_order(of: Seq<Piece>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i] matches Piece::Wild(run) ==> run.but.len() == 0
            ==> !run.after)
}

/// The parts of the pieces find what the parts they were gathered from find,
/// where every run of them is written.
pub proof fn lemma_gathered(done: Seq<Piece>, of: Seq<Part>, folds: bool, path: bool)
    requires
        in_order(done),
        gathered(done, of, folds, path) is Some,
        all_written(gathered(done, of, folds, path)->0),
    ensures
        all_written(done),
        same(canon_all(gathered(done, of, folds, path)->0), canon_all(done) + of, folds),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(canon_all(done) + of =~= canon_all(done));
    } else {
        let more = added(done, of[0], folds, path)->0;
        let rest = of.skip(1);
        let all = gathered(more, rest, folds, path)->0;
        lemma_in_order(done, of[0], folds, path);
        lemma_gathered(more, rest, folds, path);
        lemma_added(done, of[0], folds, path);
        lemma_same_behind(canon_all(more), canon_all(done) + seq![of[0]], rest, folds);
        assert(canon_all(done) + seq![of[0]] + rest =~= canon_all(done) + of);
    }
}

} // verus!
