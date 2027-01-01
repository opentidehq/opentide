//! Whether Java cases a text otherwise than Unicode's simple mapping does, as a
//! test of a module.
//!
//! What is proved: the test holds of a value exactly where its text has a
//! character that [`java_cased`](super::super::meaning::texts::java_cased) leaves
//! out, for upper case or for lower case. A module has no test of a character
//! class that this crate reads, so each character is a test of its own, and the
//! characters are the code points of the sets that `meaning` names.
#![cfg_attr(not(verus_keep_ghost), allow(unused_imports))]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::contains;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::is_char_value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, says};
use crate::placed::put;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_any_tells, tells, true_when, worth};
use crate::words::Case;

use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::compared::{meant, text_is};
#[cfg(verus_keep_ghost)]
use super::super::meaning::texts::{java_cased, lower_special, newer_case, upper_special};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

verus! {

/// Whether Java cases a character otherwise than Unicode's simple mapping does,
/// for upper case or for lower case.
pub open spec fn special(up: bool, c: char) -> bool {
    newer_case(c) || if up {
        upper_special(c)
    } else {
        lower_special(c)
    }
}

/// Whether a code point is one of some.
pub open spec fn among(points: Seq<u32>, n: u32) -> bool {
    exists|j: int| 0 <= j < points.len() && #[trigger] points[j] == n
}

/// Every code point from one to another, after those that stand in `out`.
fn push_range(out: &mut Vec<u32>, lo: u32, hi: u32)
    requires
        lo <= hi <= 0x10FFFF,
    ensures
        forall|n: u32| among(final(out)@, n) <==> (among(old(out)@, n) || lo <= n <= hi),
{
    let mut n = lo;
    while n <= hi
        invariant
            lo <= n <= hi + 1,
            hi <= 0x10FFFF,
            forall|m: u32| among(out@, m) <==> (among(old(out)@, m) || lo <= m < n),
        decreases hi + 1 - n,
    {
        let ghost before = out@;
        out.push(n);
        proof {
            assert forall|m: u32| among(out@, m) <==> (among(old(out)@, m) || lo <= m < n + 1) by {
                if among(out@, m) {
                    let j = choose|j: int| 0 <= j < out@.len() && out@[j] == m;
                    if j < before.len() {
                        assert(before[j] == m);
                    }
                }
                if m == n {
                    assert(out@[before.len() as int] == m);
                } else if among(before, m) {
                    let j = choose|j: int| 0 <= j < before.len() && before[j] == m;
                    assert(out@[j] == m);
                }
            }
        }
        n += 1;
    }
}

/// The code points of the characters that Java cases otherwise.
fn special_points(up: bool) -> (r: Vec<u32>)
    ensures
        forall|c: char| among(r@, c as u32) <==> special(up, c),
{
    let mut out = Vec::new();
    push_range(&mut out, 0x19b, 0x19b);
    push_range(&mut out, 0x264, 0x264);
    push_range(&mut out, 0x2c2f, 0x2c2f);
    push_range(&mut out, 0x2c5f, 0x2c5f);
    push_range(&mut out, 0x1c89, 0x1c8a);
    push_range(&mut out, 0xa7c0, 0xa7c1);
    push_range(&mut out, 0xa7cb, 0xa7dc);
    push_range(&mut out, 0x10570, 0x105bc);
    push_range(&mut out, 0x10d50, 0x10d85);
    push_range(&mut out, 0x16ea0, 0x16ed3);
    if up {
        push_range(&mut out, 0xdf, 0xdf);
        push_range(&mut out, 0x149, 0x149);
        push_range(&mut out, 0x1f0, 0x1f0);
        push_range(&mut out, 0x390, 0x390);
        push_range(&mut out, 0x3b0, 0x3b0);
        push_range(&mut out, 0x587, 0x587);
        push_range(&mut out, 0x1e96, 0x1e9a);
        push_range(&mut out, 0x1f50, 0x1f56);
        push_range(&mut out, 0x1f80, 0x1ffc);
        push_range(&mut out, 0xfb00, 0xfb17);
    } else {
        push_range(&mut out, 0x130, 0x130);
        push_range(&mut out, 0x3a3, 0x3a3);
    }
    proof {
        assert forall|c: char| among(out@, c as u32) <==> special(up, c) by {
            let n = c as u32;
            assert(among(Seq::<u32>::empty(), n) == false);
        }
    }
    out
}

/// A text has a character exactly where it has the text of one character.
proof fn lemma_contains_char(t: Text, c: char)
    ensures
        contains(t, seq![c]) <==> exists|i: int| 0 <= i < t.len() && t[i] == c,
{
    if contains(t, seq![c]) {
        let at = choose|at: int|
            0 <= at <= t.len() && opentide_semantics::text::starts(#[trigger] t.skip(at), seq![c]);
        assert(t.skip(at).take(1)[0] == c);
        assert(t[at] == c);
    }
    if exists|i: int| 0 <= i < t.len() && t[i] == c {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == c;
        assert(opentide_semantics::text::starts(t.skip(i), seq![c])) by {
            assert(t.skip(i).take(1) =~= seq![c]);
        }
    }
}

/// Some texts of one character each, and the code points those are of, say
/// exactly what Java cases otherwise in a text.
proof fn lemma_special_found(up: bool, points: Seq<u32>, said: Seq<Text>, t: Text)
    requires
        forall|c: char| among(points, c as u32) <==> special(up, c),
        forall|j: int|
            0 <= j < said.len() ==> (#[trigger] said[j]).len() == 1 && among(
                points,
                said[j][0] as u32,
            ),
        forall|c: char| #[trigger]
            among(points, c as u32) ==> exists|j: int| 0 <= j < said.len() && said[j] == seq![c],
    ensures
        (exists|j: int| 0 <= j < said.len() && contains(t, #[trigger] said[j])) <==> !java_cased(
            up,
            t,
        ),
{
    if exists|j: int| 0 <= j < said.len() && contains(t, #[trigger] said[j]) {
        let j = choose|j: int| 0 <= j < said.len() && contains(t, #[trigger] said[j]);
        let c = said[j][0];
        assert(said[j] =~= seq![c]);
        lemma_contains_char(t, c);
        let i = choose|i: int| 0 <= i < t.len() && t[i] == c;
        assert(special(up, t[i]));
        assert(!java_cased(up, t));
    }
    if !java_cased(up, t) {
        let i = choose|i: int| 0 <= i < t.len() && special(up, #[trigger] t[i]);
        let c = t[i];
        let j = choose|j: int| 0 <= j < said.len() && said[j] == seq![c];
        lemma_contains_char(t, c);
        assert(contains(t, said[j]));
    }
}

/// Whether a part holds of a value's text where the text has some characters: the
/// text of the value has them as the second says.
spec fn holds_of(read: Term, p: Predicate, x: Text) -> bool {
    forall|w: World, s: Scope, v: Value|
        #![trigger worth(w, read, s, v)]
        worth(w, read, s, v) && one_string(v) ==> true_when(
            w,
            p,
            s,
            text_is(v, means::Op::Contains, x),
        )
}

/// The parts of a test say exactly what Java cases otherwise.
proof fn lemma_told(
    w: World,
    s: Scope,
    v: Value,
    up: bool,
    points: Seq<u32>,
    said: Seq<Text>,
    each: Seq<Predicate>,
    either: Predicate,
    r: Predicate,
    read: Term,
)
    requires
        forall|c: char| #[trigger] among(points, c as u32) <==> special(up, c),
        forall|j: int|
            0 <= j < said.len() ==> (#[trigger] said[j]).len() == 1 && among(
                points,
                said[j][0] as u32,
            ),
        forall|c: char| #[trigger]
            among(points, c as u32) ==> exists|j: int| 0 <= j < said.len() && said[j] == seq![c],
        each.len() == said.len(),
        forall|j: int| 0 <= j < said.len() ==> holds_of(read, #[trigger] each[j], said[j]),
        worth(w, read, s, v),
        one_string(v),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(each, ps)),
    ensures
        true_when(w, r, s, as_text(v) matches Some(t) && !java_cased(up, t)),
{
    let hold = Seq::new(said.len(), |j: int| text_is(v, means::Op::Contains, said[j]));
    let found = as_text(v) matches Some(t) && !java_cased(up, t);
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        s,
        found,
    ) by {
        let ps = p->Any_0;
        assert forall|j: int| 0 <= j < ps.len() implies tells(w, #[trigger] ps[j], s, hold[j]) by {
            assert(holds_of(read, each[j], said[j]));
            assert(says(each[j].formal(), ps[j]));
        }
        assert(p == means::Predicate::Any(ps));
        lemma_any_tells(w, ps, s, hold);
        let some = exists|i: int| 0 <= i < hold.len() && hold[i];
        if let Some(t) = as_text(v) {
            lemma_special_found(up, points, said, t);
            assert forall|j: int| 0 <= j < said.len() implies #[trigger] hold[j] == contains(
                t,
                said[j],
            ) by {}
            if some {
                let j = choose|j: int| 0 <= j < hold.len() && hold[j];
                assert(contains(t, said[j]));
            }
            if exists|j: int| 0 <= j < said.len() && contains(t, #[trigger] said[j]) {
                let j = choose|j: int| 0 <= j < said.len() && contains(t, #[trigger] said[j]);
                assert(hold[j]);
            }
            assert(some == found);
        } else {
            assert forall|j: int| 0 <= j < said.len() implies !hold[j] by {}
            assert(some == found);
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// Whether the text of a value has this character.
    #[verus_spec(r =>
        ensures
            holds_of(*read, r, seq![c]),
    )]
    fn has_char(&self, read: &Term, c: char, at: ByteSpan) -> Predicate {
        let copy = read.again();
        proof_decl! { let ghost same = copy; }
        let mut text = String::new();
        text.push(c);
        let op = Op::Contains(Choice::of(Case::Exact));
        let r = self.against_text(copy, op, &text, false, at);
        proof! {
            assert(text@ =~= seq![c]);
            assert(meant(op) == means::Op::Contains);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) implies true_when(w, r, s, text_is(v, means::Op::Contains, seq![c])) by {
                assert(worth(w, same, s, v));
            }
        }
        r
    }

    /// Whether the text of a value is one that Java cases otherwise than Unicode's
    /// simple mapping does ([`java_cased`]).
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) ==> true_when(w, r, s,
                    as_text(v) matches Some(t) && !java_cased(up, t)),
    )]
    pub(super) fn cased_otherwise(&self, read: &Term, up: bool, at: ByteSpan) -> Predicate {
        let points = special_points(up);
        let mut parts: Vec<Predicate> = Vec::new();
        proof_decl! { let ghost mut said: Seq<Text> = Seq::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= points@.len(),
                parts@.len() == said.len(),
                forall|j: int|
                    0 <= j < said.len() ==> (#[trigger] said[j]).len() == 1 && exists|k: int| 0 <= k < i && points@[k] == said[j][0] as u32,
                forall|k: int|
                    0 <= k < i && is_char_value(#[trigger] points@[k] as nat) ==> exists|j: int| 0 <= j < said.len() && (#[trigger] said[j]).len() == 1 && said[j][0] as u32 == points@[k],
                forall|j: int| 0 <= j < said.len() ==> holds_of(*read, #[trigger] parts@[j], said[j]),
            decreases points@.len() - i,
        ))]
        while i < points.len() {
            if let Some(c) = char::from_u32(points[i]) {
                let part = self.has_char(read, c, at);
                proof_decl! { let ghost before = parts@; }
                parts.push(part);
                proof! {
                    let was = said;
                    said = said.push(seq![c]);
                    assert forall|j: int| 0 <= j < said.len() implies holds_of(*read, #[trigger] parts@[j], said[j]) by {
                        if j < was.len() {
                            assert(parts@[j] == before[j]);
                        }
                    }
                    assert forall|k: int| 0 <= k < i + 1 && is_char_value(#[trigger] points@[k] as nat) implies exists|j: int| 0 <= j < said.len() && (#[trigger] said[j]).len() == 1 && said[j][0] as u32 == points@[k] by {
                        if k == i {
                            assert(said[was.len() as int] == seq![c]);
                        } else {
                            let j = choose|j: int| 0 <= j < was.len() && (#[trigger] was[j]).len() == 1 && was[j][0] as u32 == points@[k];
                            assert(said[j] == was[j]);
                        }
                    }
                    assert forall|j: int| 0 <= j < said.len() implies (#[trigger] said[j]).len() == 1 && exists|k: int| 0 <= k < i + 1 && points@[k] == said[j][0] as u32 by {
                        if j < was.len() {
                            assert(said[j] == was[j]);
                        } else {
                            assert(said[j] == seq![c]);
                        }
                    }
                }
            } else {
                proof! {
                    assert(!is_char_value(points@[i as int] as nat));
                    assert forall|k: int| 0 <= k < i + 1 && is_char_value(#[trigger] points@[k] as nat) implies exists|j: int| 0 <= j < said.len() && (#[trigger] said[j]).len() == 1 && said[j][0] as u32 == points@[k] by {
                        assert(k != i);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost each = parts@; }
        proof! {
            assert forall|c: char| #[trigger] among(points@, c as u32) implies exists|j: int| 0 <= j < said.len() && said[j] == seq![c] by {
                let k = choose|k: int| 0 <= k < points@.len() && points@[k] == c as u32;
                assert(is_char_value(points@[k] as nat));
                let j = choose|j: int| 0 <= j < said.len() && (#[trigger] said[j]).len() == 1 && said[j][0] as u32 == points@[k];
                assert(said[j] =~= seq![c]);
            }
            assert forall|j: int| 0 <= j < said.len() implies (#[trigger] said[j]).len() == 1 && among(points@, said[j][0] as u32) by {
                let k = choose|k: int| 0 <= k < points@.len() && points@[k] == said[j][0] as u32;
            }
        }
        let any = Predicate::some_of(parts);
        let r = put(&self.s, any, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && one_string(v) implies true_when(w, r, s,
                    as_text(v) matches Some(t) && !java_cased(up, t)) by {
                lemma_told(w, s, v, up, points@, said, each, any, r, *read);
            }
        }
        r
    }
}
