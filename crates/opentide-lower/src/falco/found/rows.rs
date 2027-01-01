//! What the parts of the pieces find over the bytes of a text, said over its
//! characters: each piece takes whole characters.
use opentide_semantics::pattern::alike;
use opentide_semantics::value::Text;
use opentide_spec::{char_utf8_len, lemma_encode_scalar};
use vstd::prelude::*;
use vstd::utf8::{encode_scalar, encode_utf8, is_continuation_byte};

use crate::falco::fnmatch::{Member, Part, finds, folded, has, some_has};
use crate::falco::meaning::case_of;

use super::gathered::{Piece, Run, canon, canon_all, is_written, ones, run_if};

verus! {

/// Whether one of the bytes of a bracket may be a member: a byte of one
/// character, below 0x80.
pub open spec fn held(of: Seq<Member>, c: char, folds: bool) -> bool {
    c < '\u{80}' && some_has(of, c as u8, folds)
}

/// How many bytes the characters between two places have.
pub open spec fn wide(s: Text, from: int, to: int) -> nat
    decreases to - from,
{
    if from >= to {
        0
    } else {
        char_utf8_len(s[from]) + wide(s, from + 1, to)
    }
}

/// Whether a piece takes what stands between two places of a text.
pub open spec fn takes(of: Piece, folds: bool, s: Text, from: int, to: int) -> bool {
    &&& 0 <= from <= to <= s.len()
    &&& match of {
        Piece::Text(t) => to == from + t.len() && forall|k: int|
            0 <= k < t.len() ==> alike(case_of(folds), #[trigger] t[k], s[from + k]),
        Piece::Of(m) => to == from + 1 && held(m, s[from], folds),
        Piece::Wild(run) => if run.but.len() == 0 {
            &&& wide(s, from, to) >= run.marks
            &&& !run.before ==> wide(s, from, to) == run.marks
        } else {
            exists|i: int|
                from <= i < to && !held(run.but[0], #[trigger] s[i], folds) && (!run.before
                    && !run.after ==> s[i] < '\u{80}') && (!run.before ==> i == from) && (!run.after
                    ==> to == i + 1)
        },
    }
}

/// Whether some pieces, one behind the other, take it.
pub open spec fn row(of: Seq<Piece>, folds: bool, s: Text, from: int, to: int) -> bool
    decreases of.len(),
{
    if of.len() == 0 {
        0 <= from == to <= s.len()
    } else {
        exists|mid: int| #[trigger]
            takes(of[0], folds, s, from, mid) && row(of.skip(1), folds, s, mid, to)
    }
}

/// Whether the members of a bracket are ones that are written.
pub open spec fn are_low(of: Seq<Member>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i] matches Member::Range(low, high) ==> low <= high
            && high <= '\u{7f}')
}

/// What a gathered piece is like.
pub open spec fn is_good(of: Piece) -> bool {
    match of {
        Piece::Text(t) => t.len() > 0,
        Piece::Of(m) => are_low(m),
        Piece::Wild(run) => {
            &&& run.but.len() > 0 ==> are_low(run.but[0])
            &&& run.but.len() == 0 ==> !run.after && (run.before || run.marks > 0)
        },
    }
}

/// Each is, and no run stands behind a run.
pub open spec fn are_good(of: Seq<Piece>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> is_good(#[trigger] of[i])
    &&& forall|i: int| 0 < i < of.len() && of[i - 1] is Wild ==> !(#[trigger] of[i] is Wild)
}

// Bytes and characters.
/// The bytes of a text from a character on.
pub open spec fn rest(s: Text, from: int) -> Seq<u8> {
    encode_utf8(s.skip(from))
}

proof fn lemma_rest(s: Text, from: int)
    requires
        0 <= from < s.len(),
    ensures
        rest(s, from) == encode_scalar(s[from] as u32) + rest(s, from + 1),
        encode_scalar(s[from] as u32).len() == char_utf8_len(s[from]),
        rest(s, from).skip(char_utf8_len(s[from]) as int) == rest(s, from + 1),
{
    lemma_encode_scalar(s[from]);
    assert(s.skip(from)[0] == s[from]);
    assert(s.skip(from).drop_first() =~= s.skip(from + 1));
    assert(rest(s, from).skip(char_utf8_len(s[from]) as int) =~= rest(s, from + 1));
}

/// A byte at which no character starts.
proof fn lemma_end(s: Text, from: int)
    requires
        0 <= from <= s.len(),
    ensures
        from == s.len() <==> rest(s, from).len() == 0,
{
    if from < s.len() {
        lemma_rest(s, from);
    } else {
        assert(s.skip(from) =~= Seq::<char>::empty());
    }
}

/// Whether a byte is where a character starts, or the end.
pub open spec fn starts_at(b: Seq<u8>, k: int) -> bool {
    k == b.len() || (0 <= k < b.len() && !is_continuation_byte(b[k]))
}

/// A place where a character starts is the start of one.
proof fn lemma_starts(s: Text, from: int, k: int) -> (to: int)
    requires
        0 <= from <= s.len(),
        0 <= k <= rest(s, from).len(),
        starts_at(rest(s, from), k),
    ensures
        from <= to <= s.len(),
        rest(s, from).skip(k) == rest(s, to),
        wide(s, from, to) == k,
    decreases s.len() - from,
{
    lemma_end(s, from);
    if k == 0 {
        assert(rest(s, from).skip(0) =~= rest(s, from));
        from
    } else {
        lemma_rest(s, from);
        lemma_encode_scalar(s[from]);
        let own = encode_scalar(s[from] as u32);
        let w = own.len() as int;
        if k < w {
            assert(rest(s, from)[k] == own[k]);
            assert(false);
        }
        let behind = rest(s, from + 1);
        if k < rest(s, from).len() {
            assert(rest(s, from)[k] == behind[k - w]);
        }
        let to = lemma_starts(s, from + 1, k - w);
        assert(rest(s, from).skip(k) =~= behind.skip(k - w));
        to
    }
}

/// The places behind some whole characters are starts.
proof fn lemma_wide(s: Text, from: int, to: int)
    requires
        0 <= from <= to <= s.len(),
    ensures
        wide(s, from, to) <= rest(s, from).len(),
        rest(s, from).skip(wide(s, from, to) as int) == rest(s, to),
    decreases to - from,
{
    if from == to {
        assert(rest(s, from).skip(0) =~= rest(s, from));
    } else {
        lemma_rest(s, from);
        lemma_wide(s, from + 1, to);
        let w = char_utf8_len(s[from]) as int;
        assert(rest(s, from).skip(w + wide(s, from + 1, to)) =~= rest(s, from + 1).skip(
            wide(s, from + 1, to) as int,
        ));
    }
}

// One part.
/// `*`.
proof fn lemma_part_run(behind: Seq<Part>, t: Seq<u8>, folds: bool, n: int)
    requires
        0 <= n <= t.len(),
        finds(behind, t.skip(n), folds),
    ensures
        finds(seq![Part::Run] + behind, t, folds),
{
    reveal_with_fuel(finds, 2);
    let all = seq![Part::Run] + behind;
    assert(all[0] == Part::Run);
    assert(all.skip(1) =~= behind);
    assert(finds(all.skip(1), t.skip(n), folds));
}

proof fn lemma_run_gives(behind: Seq<Part>, t: Seq<u8>, folds: bool) -> (n: int)
    requires
        finds(seq![Part::Run] + behind, t, folds),
    ensures
        0 <= n <= t.len(),
        finds(behind, t.skip(n), folds),
{
    reveal_with_fuel(finds, 2);
    let all = seq![Part::Run] + behind;
    assert(all[0] == Part::Run);
    assert(all.skip(1) =~= behind);
    choose|n: int| 0 <= n <= t.len() && finds(all.skip(1), #[trigger] t.skip(n), folds)
}

/// So many `?`.
proof fn lemma_part_ones(count: nat, behind: Seq<Part>, t: Seq<u8>, folds: bool)
    ensures
        finds(ones(count) + behind, t, folds) == (count <= t.len() && finds(
            behind,
            t.skip(count as int),
            folds,
        )),
    decreases count,
{
    if count == 0 {
        assert(ones(0) + behind =~= behind);
        assert(t.skip(0) =~= t);
    } else {
        let less = (count - 1) as nat;
        let one = seq![Part::One] + behind;
        assert(ones(count) + behind =~= ones(less) + one);
        lemma_part_ones(less, one, t, folds);
        if less <= t.len() {
            let u = t.skip(less as int);
            assert(one[0] == Part::One);
            assert(one.skip(1) =~= behind);
            if u.len() > 0 {
                assert(u.skip(1) =~= t.skip(count as int));
            }
        }
    }
}

/// A character as itself: the bytes are those of one character that counts as it.
proof fn lemma_part_is(c: char, behind: Seq<Part>, s: Text, from: int, folds: bool)
    requires
        0 <= from <= s.len(),
    ensures
        finds(seq![Part::Is(c)] + behind, rest(s, from), folds) == (from < s.len() && alike(
            case_of(folds),
            c,
            s[from],
        ) && finds(behind, rest(s, from + 1), folds)),
{
    let all = seq![Part::Is(c)] + behind;
    let b = rest(s, from);
    assert(all[0] == Part::Is(c));
    assert(all.skip(1) =~= behind);
    let own = encode_utf8(seq![c]);
    lemma_encode_scalar(c);
    lemma_one_char(c);
    lemma_end(s, from);
    if from < s.len() {
        let d = s[from];
        lemma_rest(s, from);
        lemma_encode_scalar(d);
        let theirs = encode_scalar(d as u32);
        let matched = own.len() <= b.len() && forall|i: int|
            0 <= i < own.len() ==> folded(#[trigger] own[i], folds) == folded(b[i], folds);
        if alike(case_of(folds), c, d) {
            lemma_alike_bytes(c, d, folds);
            assert(own.len() == theirs.len());
            assert forall|i: int| 0 <= i < own.len() implies folded(#[trigger] own[i], folds)
                == folded(b[i], folds) by {
                assert(b[i] == theirs[i]);
            }
            assert(b.skip(own.len() as int) == rest(s, from + 1));
        }
        if matched {
            assert(folded(own[0], folds) == folded(b[0], folds));
            assert(b[0] == theirs[0]);
            assert(b.take(theirs.len() as int) =~= theirs);
            lemma_bytes_alike(c, d, b, folds);
            lemma_alike_bytes(c, d, folds);
            assert(own.len() == theirs.len());
        }
    }
}

proof fn lemma_one_char(c: char)
    ensures
        encode_utf8(seq![c]) == encode_scalar(c as u32),
{
    vstd::utf8::encode_utf8_push(Seq::empty(), c);
    assert(Seq::<char>::empty().push(c) =~= seq![c]);
    assert(encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
    assert(encode_utf8(seq![c]) =~= encode_scalar(c as u32));
}

/// The bytes of two characters that count as each other do.
proof fn lemma_alike_bytes(c: char, d: char, folds: bool)
    requires
        alike(case_of(folds), c, d),
    ensures
        encode_scalar(c as u32).len() == encode_scalar(d as u32).len(),
        forall|i: int|
            0 <= i < encode_scalar(c as u32).len() ==> folded(
                #[trigger] encode_scalar(c as u32)[i],
                folds,
            ) == folded(encode_scalar(d as u32)[i], folds),
{
    lemma_encode_scalar(c);
    lemma_encode_scalar(d);
    if c != d {
        assert(folds);
        assert((c as u32) < 0x80 && (d as u32) < 0x80);
        assert(encode_scalar(c as u32)[0] as char == c);
        assert(encode_scalar(d as u32)[0] as char == d);
    }
}

/// Bytes that begin as those of a character begin that character.
proof fn lemma_bytes_alike(c: char, d: char, b: Seq<u8>, folds: bool)
    requires
        encode_scalar(d as u32).len() <= b.len(),
        b.take(encode_scalar(d as u32).len() as int) == encode_scalar(d as u32),
        encode_scalar(c as u32).len() <= b.len(),
        forall|i: int|
            0 <= i < encode_scalar(c as u32).len() ==> folded(
                #[trigger] encode_scalar(c as u32)[i],
                folds,
            ) == folded(b[i], folds),
    ensures
        alike(case_of(folds), c, d),
{
    lemma_encode_scalar(c);
    lemma_encode_scalar(d);
    let (own, theirs) = (encode_scalar(c as u32), encode_scalar(d as u32));
    assert(b[0] == theirs[0]) by {
        assert(b.take(theirs.len() as int)[0] == b[0]);
    }
    assert(folded(own[0], folds) == folded(b[0], folds));
    if (c as u32) < 0x80 {
        assert(own[0] as char == c);
        assert((d as u32) < 0x80);
        assert(theirs[0] as char == d);
    } else {
        // No byte of it is below 0x80, where alone letters are folded.
        assert forall|i: int| 0 <= i < own.len() implies #[trigger] own[i] == b[i] && own[i]
            >= 0x80 by {
            if i > 0 {
                assert(is_continuation_byte(own[i]));
            }
            assert(folded(own[i], folds) == folded(b[i], folds));
        }
        assert((d as u32) >= 0x80);
        vstd::utf8::encode_utf8_first_scalar(seq![c]);
        vstd::utf8::encode_utf8_first_scalar(seq![d]);
        lemma_one_char(c);
        lemma_one_char(d);
        vstd::utf8::encode_utf8_decode_utf8(seq![c]);
        vstd::utf8::encode_utf8_decode_utf8(seq![d]);
        lemma_same_lead(own, theirs, b);
    }
}

/// Two characters whose bytes both begin a text are one.
proof fn lemma_same_lead(own: Seq<u8>, theirs: Seq<u8>, b: Seq<u8>)
    requires
        own.len() <= b.len(),
        theirs.len() <= b.len(),
        forall|i: int| 0 <= i < own.len() ==> #[trigger] own[i] == b[i],
        b.take(theirs.len() as int) == theirs,
    ensures
        own.len() <= theirs.len() ==> own == theirs.take(own.len() as int),
        theirs.len() <= own.len() ==> theirs == own.take(theirs.len() as int),
{
    assert forall|i: int| 0 <= i < theirs.len() implies #[trigger] theirs[i] == b[i] by {
        assert(b.take(theirs.len() as int)[i] == b[i]);
    }
    if own.len() <= theirs.len() {
        assert(own =~= theirs.take(own.len() as int));
    }
    if theirs.len() <= own.len() {
        assert(theirs =~= own.take(theirs.len() as int));
    }
}

/// A byte that a member has is below 0x80.
proof fn lemma_has_low(of: Seq<Member>, b: u8, folds: bool)
    requires
        are_low(of),
        some_has(of, b, folds),
    ensures
        b < 0x80,
{
    let i = choose|i: int| 0 <= i < of.len() && has(#[trigger] of[i], b, folds);
    assert(has(of[i], b, folds));
}

/// A bracket of one byte.
proof fn lemma_part_of(negated: bool, of: Seq<Member>, behind: Seq<Part>, t: Seq<u8>, folds: bool)
    ensures
        finds(seq![Part::Of(negated, of)] + behind, t, folds) == (t.len() > 0 && some_has(
            of,
            t[0],
            folds,
        ) != negated && finds(behind, t.skip(1), folds)),
{
    let all = seq![Part::Of(negated, of)] + behind;
    reveal_with_fuel(finds, 2);
    assert(all[0] == Part::Of(negated, of));
    assert(all.skip(1) =~= behind);
}

// One piece.
/// Characters as themselves.
proof fn lemma_text(t: Text, behind: Seq<Part>, s: Text, from: int, folds: bool)
    requires
        0 <= from <= s.len(),
    ensures
        finds(t.map_values(|c: char| Part::Is(c)) + behind, rest(s, from), folds) == (from + t.len()
            <= s.len() && (forall|k: int|
            0 <= k < t.len() ==> alike(case_of(folds), #[trigger] t[k], s[from + k])) && finds(
            behind,
            rest(s, from + t.len()),
            folds,
        )),
    decreases t.len(),
{
    let parts = t.map_values(|c: char| Part::Is(c));
    if t.len() == 0 {
        assert(parts + behind =~= behind);
    } else {
        let less = t.skip(1);
        let more = less.map_values(|c: char| Part::Is(c)) + behind;
        assert(parts + behind =~= seq![Part::Is(t[0])] + more);
        lemma_part_is(t[0], more, s, from, folds);
        if from < s.len() {
            lemma_text(less, behind, s, from + 1, folds);
            assert forall|k: int| 0 <= k < less.len() implies #[trigger] less[k] == t[k + 1] by {}
            if from + t.len() <= s.len() {
                if forall|k: int|
                    0 <= k < less.len() ==> alike(
                        case_of(folds),
                        #[trigger] less[k],
                        s[from + 1 + k],
                    ) {
                    if alike(case_of(folds), t[0], s[from]) {
                        assert forall|k: int| 0 <= k < t.len() implies alike(
                            case_of(folds),
                            #[trigger] t[k],
                            s[from + k],
                        ) by {
                            if k > 0 {
                                assert(less[k - 1] == t[k]);
                            }
                        }
                    }
                }
                if forall|k: int|
                    0 <= k < t.len() ==> alike(case_of(folds), #[trigger] t[k], s[from + k]) {
                    assert forall|k: int| 0 <= k < less.len() implies alike(
                        case_of(folds),
                        #[trigger] less[k],
                        s[from + 1 + k],
                    ) by {
                        assert(alike(case_of(folds), t[k + 1], s[from + (k + 1)]));
                    }
                    assert(alike(case_of(folds), t[0], s[from + 0]));
                }
            }
        }
    }
}

/// Whether some parts find only from where a character starts.
pub open spec fn keeps_whole(of: Seq<Part>, folds: bool) -> bool {
    forall|s: Text, from: int, k: int|
        0 <= from <= s.len() && 0 <= k <= rest(s, from).len() && #[trigger] finds(
            of,
            rest(s, from).skip(k),
            folds,
        ) ==> starts_at(rest(s, from), k)
}

/// The parts of pieces that no run leads do.
proof fn lemma_keeps(of: Seq<Piece>, folds: bool)
    requires
        are_good(of),
        of.len() > 0 ==> !(of[0] is Wild),
    ensures
        keeps_whole(canon_all(of), folds),
{
    assert forall|s: Text, from: int, k: int|
        0 <= from <= s.len() && 0 <= k <= rest(s, from).len() && #[trigger] finds(
            canon_all(of),
            rest(s, from).skip(k),
            folds,
        ) implies starts_at(rest(s, from), k) by {
        let b = rest(s, from);
        let t = b.skip(k);
        if of.len() == 0 {
            assert(canon_all(of) =~= Seq::<Part>::empty());
        } else {
            let behind = canon_all(of.skip(1));
            assert(is_good(of[0]));
            if k < b.len() {
                assert(t[0] == b[k]);
                match of[0] {
                    Piece::Text(text) => {
                        let c = text[0];
                        let more = text.skip(1).map_values(|c: char| Part::Is(c)) + behind;
                        assert(canon_all(of) =~= seq![Part::Is(c)] + more);
                        let all = seq![Part::Is(c)] + more;
                        assert(all[0] == Part::Is(c));
                        let own = encode_utf8(seq![c]);
                        lemma_encode_scalar(c);
                        lemma_one_char(c);
                        assert(folded(own[0], folds) == folded(t[0], folds));
                    },
                    Piece::Of(m) => {
                        assert(canon_all(of) =~= seq![Part::Of(false, m)] + behind);
                        lemma_part_of(false, m, behind, t, folds);
                        lemma_has_low(m, t[0], folds);
                    },
                    Piece::Wild(_) => {},
                }
            }
        }
    }
}

/// A run of `?`, with a `*` before them or without.
proof fn lemma_marks(
    before: bool,
    count: nat,
    behind: Seq<Part>,
    s: Text,
    from: int,
    folds: bool,
) -> (to: int)
    requires
        0 <= from <= s.len(),
        keeps_whole(behind, folds),
        finds(run_if(before) + ones(count) + behind, rest(s, from), folds),
    ensures
        from <= to <= s.len(),
        wide(s, from, to) >= count,
        !before ==> wide(s, from, to) == count,
        finds(behind, rest(s, to), folds),
{
    let b = rest(s, from);
    let mut skipped = 0int;
    if before {
        assert(run_if(before) + ones(count) + behind =~= seq![Part::Run] + (ones(count) + behind));
        skipped = lemma_run_gives(ones(count) + behind, b, folds);
    } else {
        assert(run_if(before) + ones(count) + behind =~= ones(count) + behind);
        assert(b.skip(0) =~= b);
    }
    lemma_part_ones(count, behind, b.skip(skipped), folds);
    let k = skipped + count;
    assert(b.skip(skipped).skip(count as int) =~= b.skip(k));
    assert(finds(behind, b.skip(k), folds));
    lemma_starts(s, from, k)
}

proof fn lemma_marks_back(
    before: bool,
    count: nat,
    behind: Seq<Part>,
    s: Text,
    from: int,
    to: int,
    folds: bool,
)
    requires
        0 <= from <= to <= s.len(),
        wide(s, from, to) >= count,
        !before ==> wide(s, from, to) == count,
        finds(behind, rest(s, to), folds),
    ensures
        finds(run_if(before) + ones(count) + behind, rest(s, from), folds),
{
    let b = rest(s, from);
    lemma_wide(s, from, to);
    let skipped = wide(s, from, to) - count;
    lemma_part_ones(count, behind, b.skip(skipped), folds);
    assert(b.skip(skipped).skip(count as int) =~= b.skip(wide(s, from, to) as int));
    if before {
        lemma_part_run(ones(count) + behind, b, folds, skipped);
        assert(run_if(before) + ones(count) + behind =~= seq![Part::Run] + (ones(count) + behind));
    } else {
        assert(b.skip(0) =~= b);
        assert(run_if(before) + ones(count) + behind =~= ones(count) + behind);
    }
}

// Bytes of a character among others.
proof fn lemma_wide_add(s: Text, from: int, mid: int, to: int)
    requires
        0 <= from <= mid <= to <= s.len(),
    ensures
        wide(s, from, to) == wide(s, from, mid) + wide(s, mid, to),
    decreases mid - from,
{
    if from < mid {
        lemma_wide_add(s, from + 1, mid, to);
    }
}

proof fn lemma_wide_one(s: Text, from: int)
    requires
        0 <= from < s.len(),
    ensures
        wide(s, from, from + 1) == char_utf8_len(s[from]),
{
    assert(wide(s, from + 1, from + 1) == 0);
}

/// The byte of a character: its own below 0x80, and none of those else.
proof fn lemma_byte(s: Text, from: int, i: int, k: int)
    requires
        0 <= from <= i < s.len(),
        wide(s, from, i) <= k < wide(s, from, i) + char_utf8_len(s[i]),
    ensures
        k < rest(s, from).len(),
        s[i] < '\u{80}' ==> k == wide(s, from, i) && rest(s, from)[k] == s[i] as u8,
        s[i] >= '\u{80}' ==> rest(s, from)[k] >= 0x80,
{
    lemma_wide(s, from, i);
    lemma_rest(s, i);
    lemma_encode_scalar(s[i]);
    let w = wide(s, from, i) as int;
    let own = encode_scalar(s[i] as u32);
    assert(rest(s, from).skip(w) == rest(s, i));
    assert(rest(s, from)[k] == rest(s, from).skip(w)[k - w]);
    assert(rest(s, i)[k - w] == own[k - w]);
    if s[i] >= '\u{80}' && k > w {
        assert(is_continuation_byte(own[k - w]));
    }
}

/// The character that a byte is of.
proof fn lemma_char_at(s: Text, from: int, k: int) -> (i: int)
    requires
        0 <= from <= s.len(),
        0 <= k < rest(s, from).len(),
    ensures
        from <= i < s.len(),
        wide(s, from, i) <= k < wide(s, from, i) + char_utf8_len(s[i]),
    decreases s.len() - from,
{
    lemma_end(s, from);
    lemma_rest(s, from);
    let w = char_utf8_len(s[from]) as int;
    if k < w {
        from
    } else {
        let i = lemma_char_at(s, from + 1, k - w);
        i
    }
}

/// A negated bracket, with a `*` on either side or not: what it finds.
proof fn lemma_but(
    before: bool,
    after: bool,
    of: Seq<Member>,
    behind: Seq<Part>,
    t: Seq<u8>,
    folds: bool,
) -> (at: (int, int))
    requires
        finds(run_if(before) + seq![Part::Of(true, of)] + run_if(after) + behind, t, folds),
    ensures
        0 <= at.0 < at.1 <= t.len(),
        !before ==> at.0 == 0,
        !after ==> at.1 == at.0 + 1,
        !some_has(of, t[at.0], folds),
        finds(behind, t.skip(at.1), folds),
{
    let tail = run_if(after) + behind;
    let here = seq![Part::Of(true, of)] + tail;
    let mut k = 0int;
    if before {
        assert(run_if(before) + seq![Part::Of(true, of)] + run_if(after) + behind =~= seq![
            Part::Run,
        ] + here);
        k = lemma_run_gives(here, t, folds);
    } else {
        assert(run_if(before) + seq![Part::Of(true, of)] + run_if(after) + behind =~= here);
        assert(t.skip(0) =~= t);
    }
    let u = t.skip(k);
    lemma_part_of(true, of, tail, u, folds);
    assert(u[0] == t[k]);
    assert(u.skip(1) =~= t.skip(k + 1));
    if after {
        assert(tail =~= seq![Part::Run] + behind);
        let n = lemma_run_gives(behind, t.skip(k + 1), folds);
        assert(t.skip(k + 1).skip(n) =~= t.skip(k + 1 + n));
        (k, k + 1 + n)
    } else {
        assert(tail =~= behind);
        (k, k + 1)
    }
}

proof fn lemma_but_back(
    before: bool,
    after: bool,
    of: Seq<Member>,
    behind: Seq<Part>,
    t: Seq<u8>,
    folds: bool,
    k: int,
    end: int,
)
    requires
        0 <= k < end <= t.len(),
        !before ==> k == 0,
        !after ==> end == k + 1,
        !some_has(of, t[k], folds),
        finds(behind, t.skip(end), folds),
    ensures
        finds(run_if(before) + seq![Part::Of(true, of)] + run_if(after) + behind, t, folds),
{
    let tail = run_if(after) + behind;
    let here = seq![Part::Of(true, of)] + tail;
    let u = t.skip(k);
    if after {
        assert(tail =~= seq![Part::Run] + behind);
        assert(t.skip(k + 1).skip(end - k - 1) =~= t.skip(end));
        lemma_part_run(behind, t.skip(k + 1), folds, end - k - 1);
    } else {
        assert(tail =~= behind);
    }
    assert(u.skip(1) =~= t.skip(k + 1));
    assert(u[0] == t[k]);
    lemma_part_of(true, of, tail, u, folds);
    if before {
        lemma_part_run(here, t, folds, k);
        assert(run_if(before) + seq![Part::Of(true, of)] + run_if(after) + behind =~= seq![
            Part::Run,
        ] + here);
    } else {
        assert(t.skip(0) =~= t);
        assert(run_if(before) + seq![Part::Of(true, of)] + run_if(after) + behind =~= here);
    }
}

/// A run with a negated bracket takes whole characters.
proof fn lemma_wild_but(run: Run, behind: Seq<Part>, s: Text, from: int, folds: bool) -> (to: int)
    requires
        0 <= from <= s.len(),
        run.but.len() == 1,
        are_low(run.but[0]),
        keeps_whole(behind, folds),
        finds(canon(Piece::Wild(run)) + behind, rest(s, from), folds),
    ensures
        takes(Piece::Wild(run), folds, s, from, to),
        finds(behind, rest(s, to), folds),
{
    let (before, after, of) = (run.before, run.after, run.but[0]);
    let t = rest(s, from);
    assert(canon(Piece::Wild(run)) + behind =~= run_if(before) + seq![Part::Of(true, of)] + run_if(
        after,
    ) + behind);
    let (k, end) = lemma_but(before, after, of, behind, t, folds);
    assert(finds(behind, rest(s, from).skip(end), folds));
    let to = lemma_starts(s, from, end);
    let i = lemma_char_at(s, from, k);
    if i >= to {
        lemma_wide_add(s, from, to, i);
        assert(false);
    }
    lemma_byte(s, from, i, k);
    assert(!held(of, s[i], folds));
    if !before {
        if i > from {
            lemma_wide_add(s, from, from + 1, i);
            lemma_wide_one(s, from);
            assert(false);
        }
    }
    if !after {
        lemma_wide_add(s, from, i, to);
        lemma_wide_add(s, i, i + 1, to);
        lemma_wide_one(s, i);
        if before {
            // The byte is the last of what is taken, and so of its character.
            if s[i] < '\u{80}' {
                assert(wide(s, i + 1, to) == 0);
            } else if wide(s, i + 1, to) > 0 {
                // A byte in the middle of a character: take the last one.
                assert(wide(s, from, i) <= end - 1);
            }
        }
        if i + 1 < to {
            lemma_wide_add(s, i + 1, i + 2, to);
            lemma_wide_one(s, i + 1);
        }
    }
    assert(!before && !after ==> s[i] < '\u{80}');
    to
}

proof fn lemma_wild_but_back(run: Run, behind: Seq<Part>, s: Text, from: int, to: int, folds: bool)
    requires
        0 <= from <= s.len(),
        run.but.len() == 1,
        are_low(run.but[0]),
        takes(Piece::Wild(run), folds, s, from, to),
        finds(behind, rest(s, to), folds),
    ensures
        finds(canon(Piece::Wild(run)) + behind, rest(s, from), folds),
{
    let (before, after, of) = (run.before, run.after, run.but[0]);
    let t = rest(s, from);
    let i = choose|i: int|
        from <= i < to && !held(of, #[trigger] s[i], folds) && (!before && !after ==> s[i]
            < '\u{80}') && (!before ==> i == from) && (!after ==> to == i + 1);
    assert(canon(Piece::Wild(run)) + behind =~= run_if(before) + seq![Part::Of(true, of)] + run_if(
        after,
    ) + behind);
    lemma_wide(s, from, to);
    lemma_wide_add(s, from, i, to);
    lemma_wide_add(s, i, i + 1, to);
    lemma_wide_one(s, i);
    assert(wide(s, from, from) == 0);
    let end = wide(s, from, to) as int;
    let k = if !before {
        0
    } else if !after {
        end - 1
    } else {
        wide(s, from, i) as int
    };
    if !after {
        assert(wide(s, i + 1, to) == 0);
    }
    lemma_byte(s, from, i, k);
    if some_has(of, t[k], folds) {
        lemma_has_low(of, t[k], folds);
        assert(s[i] < '\u{80}');
        assert(held(of, s[i], folds));
    }
    lemma_but_back(before, after, of, behind, t, folds, k, end);
}

/// What one piece finds, whatever stands behind it.
proof fn lemma_piece(of: Piece, behind: Seq<Part>, s: Text, from: int, folds: bool) -> (to: int)
    requires
        0 <= from <= s.len(),
        is_good(of),
        is_written(of),
        of is Wild ==> keeps_whole(behind, folds),
        finds(canon(of) + behind, rest(s, from), folds),
    ensures
        takes(of, folds, s, from, to),
        finds(behind, rest(s, to), folds),
{
    let t = rest(s, from);
    match of {
        Piece::Text(text) => {
            lemma_text(text, behind, s, from, folds);
            from + text.len()
        },
        Piece::Of(m) => {
            lemma_part_of(false, m, behind, t, folds);
            lemma_end(s, from);
            lemma_rest(s, from);
            lemma_has_low(m, t[0], folds);
            lemma_wide_one(s, from);
            assert(wide(s, from, from) == 0);
            lemma_byte(s, from, from, 0);
            assert(t.skip(1) =~= rest(s, from + 1));
            from + 1
        },
        Piece::Wild(run) => {
            if run.but.len() == 0 {
                lemma_marks(run.before, run.marks, behind, s, from, folds)
            } else {
                lemma_wild_but(run, behind, s, from, folds)
            }
        },
    }
}

proof fn lemma_piece_back(of: Piece, behind: Seq<Part>, s: Text, from: int, to: int, folds: bool)
    requires
        0 <= from <= s.len(),
        is_good(of),
        is_written(of),
        takes(of, folds, s, from, to),
        finds(behind, rest(s, to), folds),
    ensures
        finds(canon(of) + behind, rest(s, from), folds),
{
    let t = rest(s, from);
    match of {
        Piece::Text(text) => {
            lemma_text(text, behind, s, from, folds);
        },
        Piece::Of(m) => {
            lemma_part_of(false, m, behind, t, folds);
            lemma_end(s, from);
            lemma_rest(s, from);
            lemma_wide_one(s, from);
            assert(wide(s, from, from) == 0);
            lemma_byte(s, from, from, 0);
            assert(t.skip(1) =~= rest(s, from + 1));
        },
        Piece::Wild(run) => {
            if run.but.len() == 0 {
                lemma_marks_back(run.before, run.marks, behind, s, from, to, folds);
            } else {
                lemma_wild_but_back(run, behind, s, from, to, folds);
            }
        },
    }
}

/// The parts of the pieces find the bytes of the characters that the pieces,
/// one behind the other, take.
pub proof fn lemma_row(of: Seq<Piece>, s: Text, from: int, folds: bool)
    requires
        are_good(of),
        forall|i: int| 0 <= i < of.len() ==> is_written(#[trigger] of[i]),
        0 <= from <= s.len(),
    ensures
        finds(canon_all(of), rest(s, from), folds) == row(of, folds, s, from, s.len() as int),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(canon_all(of) =~= Seq::<Part>::empty());
        lemma_end(s, from);
    } else {
        let (one, more) = (of[0], of.skip(1));
        let behind = canon_all(more);
        assert(canon_all(of) == canon(one) + behind);
        assert forall|i: int| 0 <= i < more.len() implies is_good(#[trigger] more[i]) && is_written(
            more[i],
        ) by {
            assert(more[i] == of[i + 1]);
        }
        assert forall|i: int| 0 < i < more.len() && more[i - 1] is Wild implies !(
        #[trigger] more[i] is Wild) by {
            assert(more[i] == of[i + 1]);
            assert(more[i - 1] == of[i]);
        }
        assert(is_good(of[0]) && is_written(of[0]));
        if one is Wild {
            if more.len() > 0 {
                assert(more[0] == of[1]);
            }
            lemma_keeps(more, folds);
        }
        if finds(canon_all(of), rest(s, from), folds) {
            let to = lemma_piece(one, behind, s, from, folds);
            lemma_row(more, s, to, folds);
            assert(takes(of[0], folds, s, from, to));
        }
        if row(of, folds, s, from, s.len() as int) {
            let to = choose|mid: int| #[trigger]
                takes(of[0], folds, s, from, mid) && row(of.skip(1), folds, s, mid, s.len() as int);
            lemma_row(more, s, to, folds);
            lemma_piece_back(one, behind, s, from, to, folds);
        }
    }
}

} // verus!
