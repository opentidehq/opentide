//! What the members and the parts of a glob are like, and with them the pieces.
use opentide_semantics::value::Text;
use vstd::prelude::*;

use crate::falco::fnmatch::{
    Bracket, Member, Part, class_end, class_named, members, parts, ranged,
};
use crate::falco::globbed;

use super::bits::{is_class, is_plain_member};
use super::gathered::{Piece, added, gathered, run_of};
use super::rows::{are_good, is_good};

verus! {

/// A member as a bracket is read to have it.
pub open spec fn is_read(of: Member) -> bool {
    &&& of matches Member::Range(low, high) ==> low <= high && high <= '\u{7f}'
    &&& of matches Member::Class(named) ==> is_class(named) && !(named is Word)
}

pub open spec fn all_read(of: Seq<Member>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_read(#[trigger] of[i])
}

/// Whether what is read in a bracket has members that are, and with `some`, one.
pub open spec fn reads(of: Bracket, some: bool) -> bool {
    of matches Bracket::Ends(m, _) ==> all_read(m) && (some ==> m.len() > 0)
}

proof fn lemma_and_reads(one: Member, behind: Bracket)
    requires
        is_read(one),
        reads(behind, false),
    ensures
        reads(crate::falco::fnmatch::and(one, behind), true),
{
    if let Bracket::Ends(more, rest) = behind {
        let all = seq![one] + more;
        assert forall|i: int| 0 <= i < all.len() implies is_read(#[trigger] all[i]) by {
            if i > 0 {
                assert(all[i] == more[i - 1]);
            }
        }
    }
}

proof fn lemma_members_read(p: Text, first: bool)
    ensures
        reads(members(p, first), first),
    decreases p.len(), 0nat,
{
    if p.len() == 0 {
    } else if p[0] == ']' && !first {
    } else if p[0] == '[' && p.len() > 1 && p[1] == ':' && class_end(p.skip(2)) is Some {
        let n = class_end(p.skip(2))->0;
        if n + 4 <= p.len() {
            let one = class_named(p.subrange(2, 2 + n as int));
            reveal_strlit("word");
            reveal_strlit("alpha");
            reveal_strlit("digit");
            reveal_strlit("alnum");
            reveal_strlit("upper");
            reveal_strlit("lower");
            reveal_strlit("space");
            reveal_strlit("blank");
            reveal_strlit("punct");
            reveal_strlit("xdigit");
            reveal_strlit("cntrl");
            reveal_strlit("graph");
            reveal_strlit("print");
            assert(is_read(one));
            lemma_members_read(p.skip(4 + n as int), false);
            lemma_and_reads(one, members(p.skip(4 + n as int), false));
        }
    } else if p[0] == '[' && p.len() > 1 && (p[1] == ':' || p[1] == '.' || p[1] == '=') {
        lemma_members_read(p.skip(1), false);
        lemma_and_reads(Member::Beyond, members(p.skip(1), false));
    } else if p[0] == '\\' {
        if p.len() >= 2 {
            lemma_ranged_read(p[1], p.skip(2));
        }
    } else {
        lemma_ranged_read(p[0], p.skip(1));
    }
}

proof fn lemma_ranged_read(low: char, p: Text)
    ensures
        reads(ranged(low, p), true),
    decreases p.len(), 1nat,
{
    let one = crate::falco::fnmatch::range(low, low);
    assert(is_read(one));
    if p.len() == 1 && p[0] == '-' {
        lemma_and_reads(one, Bracket::Never(Seq::empty()));
    } else if p.len() < 2 || p[0] != '-' || p[1] == ']' {
        lemma_members_read(p, false);
        lemma_and_reads(one, members(p, false));
    } else if p[1] == '\\' {
        if p.len() >= 3 {
            lemma_members_read(p.skip(3), false);
            lemma_and_reads(crate::falco::fnmatch::range(low, p[2]), members(p.skip(3), false));
        }
    } else if p[1] == '[' {
        lemma_members_read(p.skip(2), false);
        lemma_and_reads(Member::Beyond, members(p.skip(2), false));
    } else {
        lemma_members_read(p.skip(2), false);
        lemma_and_reads(crate::falco::fnmatch::range(low, p[1]), members(p.skip(2), false));
    }
}

/// Whether a text has no `/`.
pub open spec fn slashless(p: Text) -> bool {
    forall|i: int| 0 <= i < p.len() ==> #[trigger] p[i] != '/'
}

/// A part as a glob is read to have it; in a `path` no character is a `/`.
pub open spec fn is_part(of: Part, path: bool) -> bool {
    match of {
        Part::Is(c) => path ==> c != '/',
        Part::Of(_, m) => all_read(m) && m.len() > 0,
        _ => true,
    }
}

pub open spec fn are_parts(of: Seq<Part>, path: bool) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_part(#[trigger] of[i], path)
}

proof fn lemma_slashless(p: Text, n: int)
    requires
        slashless(p),
        0 <= n <= p.len(),
    ensures
        slashless(p.skip(n)),
{
    assert forall|i: int| 0 <= i < p.skip(n).len() implies #[trigger] p.skip(n)[i] != '/' by {
        assert(p.skip(n)[i] == p[i + n]);
    }
}

pub proof fn lemma_parts_read(p: Text, path: bool)
    requires
        path ==> slashless(p),
    ensures
        parts(p) matches Some(of) ==> are_parts(of, path),
    decreases p.len(),
{
    if p.len() == 0 {
        return;
    }
    let (one, n): (Part, int) = if p[0] == '*' {
        (Part::Run, 1)
    } else if p[0] == '?' {
        (Part::One, 1)
    } else if p[0] == '\\' {
        if p.len() < 2 {
            return;
        }
        (Part::Is(p[1]), 2)
    } else if p[0] == '[' {
        let negated = p.len() > 1 && (p[1] == '!' || p[1] == '^');
        let inside = p.skip(
            if negated {
                2
            } else {
                1
            },
        );
        lemma_members_read(inside, true);
        match members(inside, true) {
            Bracket::Ends(of, rest) => if rest.len() < p.len() {
                lemma_rest_of(p, inside, true);
                (Part::Of(negated, of), p.len() - rest.len())
            } else {
                (Part::Is('['), 1)
            },
            Bracket::Never(of) => (Part::Dangling(of), 1),
            Bracket::Open => (Part::Is('['), 1),
        }
    } else {
        (Part::Is(p[0]), 1)
    };
    assert(is_part(one, path)) by {
        if path {
            assert(p[0] != '/');
            if p.len() > 1 {
                assert(p[1] != '/');
            }
        }
    }
    if path {
        lemma_slashless(p, n);
    }
    lemma_parts_read(p.skip(n), path);
    assert(parts(p) == crate::falco::fnmatch::before(one, parts(p.skip(n))));
    if let Some(more) = parts(p.skip(n)) {
        let of = seq![one] + more;
        assert forall|i: int| 0 <= i < of.len() implies is_part(#[trigger] of[i], path) by {
            if i > 0 {
                assert(of[i] == more[i - 1]);
            }
        }
    }
}

/// What is left behind a bracket is the end of the text.
proof fn lemma_rest_of(p: Text, inside: Text, first: bool)
    requires
        inside.len() <= p.len(),
        inside == p.skip(p.len() - inside.len()),
        members(inside, first) is Ends,
    ensures
        ({
            let rest = members(inside, first)->Ends_1;
            rest.len() <= inside.len() && rest == p.skip(p.len() - rest.len())
        }),
{
    lemma_members_rest(inside, first);
    let rest = members(inside, first)->Ends_1;
    assert(rest =~= p.skip(p.len() - rest.len()));
}

/// Whether what is left behind a bracket is an end of a text.
pub open spec fn ends_of(of: Bracket, p: Text) -> bool {
    of matches Bracket::Ends(_, rest) ==> rest.len() <= p.len() && rest == p.skip(
        p.len() - rest.len(),
    )
}

proof fn lemma_end_of_end(of: Bracket, p: Text, n: int)
    requires
        0 <= n <= p.len(),
        ends_of(of, p.skip(n)),
    ensures
        ends_of(of, p),
{
    if let Bracket::Ends(_, rest) = of {
        assert(rest =~= p.skip(p.len() - rest.len()));
    }
}

proof fn lemma_members_rest(p: Text, first: bool)
    ensures
        ends_of(members(p, first), p),
    decreases p.len(), 0nat,
{
    if p.len() == 0 {
    } else if p[0] == ']' && !first {
        assert(p.skip(1) =~= p.skip(p.len() - p.skip(1).len()));
    } else if p[0] == '[' && p.len() > 1 && p[1] == ':' && class_end(p.skip(2)) is Some {
        let n = class_end(p.skip(2))->0;
        if n + 4 <= p.len() {
            lemma_members_rest(p.skip(4 + n as int), false);
            lemma_end_of_end(members(p.skip(4 + n as int), false), p, 4 + n as int);
        }
    } else if p[0] == '[' && p.len() > 1 && (p[1] == ':' || p[1] == '.' || p[1] == '=') {
        lemma_members_rest(p.skip(1), false);
        lemma_end_of_end(members(p.skip(1), false), p, 1);
    } else if p[0] == '\\' {
        if p.len() >= 2 {
            lemma_ranged_rest(p[1], p.skip(2));
            lemma_end_of_end(ranged(p[1], p.skip(2)), p, 2);
        }
    } else {
        lemma_ranged_rest(p[0], p.skip(1));
        lemma_end_of_end(ranged(p[0], p.skip(1)), p, 1);
    }
}

proof fn lemma_ranged_rest(low: char, p: Text)
    ensures
        ends_of(ranged(low, p), p),
    decreases p.len(), 1nat,
{
    if p.len() == 1 && p[0] == '-' {
    } else if p.len() < 2 || p[0] != '-' || p[1] == ']' {
        lemma_members_rest(p, false);
    } else if p[1] == '\\' {
        if p.len() >= 3 {
            lemma_members_rest(p.skip(3), false);
            lemma_end_of_end(members(p.skip(3), false), p, 3);
        }
    } else {
        lemma_members_rest(p.skip(2), false);
        lemma_end_of_end(members(p.skip(2), false), p, 2);
    }
}

// The pieces.
/// A piece whose brackets are written.
pub open spec fn is_plain(of: Piece, folds: bool, path: bool) -> bool {
    match of {
        Piece::Text(t) => path ==> slashless(t),
        Piece::Of(m) => {
            &&& m.len() > 0
            &&& forall|i: int|
                0 <= i < m.len() ==> is_plain_member(#[trigger] m[i], folds) && (path
                    ==> !crate::falco::fnmatch::has(m[i], 0x2f, false))
        },
        Piece::Wild(run) => {
            &&& forall|j: int| 0 <= j < run.but.len() ==> (#[trigger] run.but[j]).len() > 0
            &&& forall|j: int, i: int|
                0 <= j < run.but.len() && 0 <= i < run.but[j].len() ==> is_plain_member(
                    #[trigger] run.but[j][i],
                    folds,
                )
        },
    }
}

pub open spec fn are_plain(of: Seq<Piece>, folds: bool, path: bool) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_plain(#[trigger] of[i], folds, path)
}

proof fn lemma_added_plain(done: Seq<Piece>, one: Part, folds: bool, path: bool)
    requires
        are_good(done),
        are_plain(done, folds, path),
        is_part(one, path),
        added(done, one, folds, path) is Some,
    ensures
        are_good(added(done, one, folds, path)->0),
        are_plain(added(done, one, folds, path)->0, folds, path),
{
    let more = added(done, one, folds, path)->0;
    let (before, run) = run_of(done);
    let merged = done.len() > 0 && done.last() is Wild;
    if merged {
        assert(done[done.len() - 1] == Piece::Wild(run));
        assert(is_good(done[done.len() - 1]) && is_plain(done[done.len() - 1], folds, path));
    }
    if done.len() > 0 {
        assert(is_good(done[done.len() - 1]) && is_plain(done[done.len() - 1], folds, path));
    }
    if let Part::Of(negated, m) = one {
        assert forall|i: int| 0 <= i < m.len() implies is_plain_member(#[trigger] m[i], folds) && (
        path && !negated ==> !crate::falco::fnmatch::has(m[i], 0x2f, false)) by {
            assert(!globbed::unwritten_member(m[i], negated, folds, path));
        }
        assert(are_low_members(m)) by {
            assert forall|i: int| 0 <= i < m.len() implies (#[trigger] m[i] matches Member::Range(
                low,
                high,
            ) ==> low <= high && high <= '\u{7f}') by {
                assert(is_plain_member(m[i], folds));
            }
        }
    }
    let n = more.len() - 1;
    let last = more[n];
    // All but the last are as they were.
    assert forall|i: int| 0 <= i < n implies #[trigger] more[i] == done[i] by {}
    assert(is_good(last) && is_plain(last, folds, path)) by {
        match one {
            Part::Is(c) => {
                let t = last->Text_0;
                assert(t.last() == c);
                if path {
                    assert forall|i: int| 0 <= i < t.len() implies #[trigger] t[i] != '/' by {
                        if i < t.len() - 1 {
                            let was = done.last()->Text_0;
                            assert(t[i] == was[i]);
                        }
                    }
                }
            },
            Part::Of(negated, m) => {
                if negated {
                    let next = last->Wild_0;
                    assert forall|j: int, i: int|
                        0 <= j < next.but.len() && 0 <= i
                            < next.but[j].len() implies is_plain_member(
                        #[trigger] next.but[j][i],
                        folds,
                    ) by {
                        if j < run.but.len() {
                            assert(next.but[j] == run.but[j]);
                        } else {
                            assert(next.but[j] == m);
                        }
                    }
                    assert forall|j: int| 0 <= j < next.but.len() implies (
                    #[trigger] next.but[j]).len() > 0 by {
                        if j < run.but.len() {
                            assert(next.but[j] == run.but[j]);
                        } else {
                            assert(next.but[j] == m);
                        }
                    }
                    if run.but.len() == 0 {
                        assert(next.but[0] == m);
                    } else {
                        assert(next.but[0] == run.but[0]);
                    }
                }
            },
            _ => {},
        }
    }
    assert forall|i: int| 0 <= i < more.len() implies is_good(#[trigger] more[i]) && is_plain(
        more[i],
        folds,
        path,
    ) by {
        if i < n {
            assert(more[i] == done[i]);
        }
    }
    assert forall|i: int| 0 < i < more.len() && more[i - 1] is Wild implies !(
    #[trigger] more[i] is Wild) by {
        if i < n {
            assert(more[i] == done[i]);
            assert(more[i - 1] == done[i - 1]);
        } else if last is Wild {
            assert(more[i - 1] == done[i - 1]);
            if merged {
                assert(done[done.len() - 1] is Wild);
            }
        }
    }
}

pub open spec fn are_low_members(of: Seq<Member>) -> bool {
    super::rows::are_low(of)
}

pub proof fn lemma_gathered_plain(done: Seq<Piece>, of: Seq<Part>, folds: bool, path: bool)
    requires
        are_good(done),
        are_plain(done, folds, path),
        are_parts(of, path),
        gathered(done, of, folds, path) is Some,
    ensures
        are_good(gathered(done, of, folds, path)->0),
        are_plain(gathered(done, of, folds, path)->0, folds, path),
    decreases of.len(),
{
    if of.len() > 0 {
        let more = added(done, of[0], folds, path)->0;
        let rest = of.skip(1);
        assert(is_part(of[0], path));
        assert forall|i: int| 0 <= i < rest.len() implies is_part(#[trigger] rest[i], path) by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_added_plain(done, of[0], folds, path);
        lemma_gathered_plain(more, rest, folds, path);
    }
}

} // verus!
