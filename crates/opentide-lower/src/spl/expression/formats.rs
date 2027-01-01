//! `strftime`'s format in the letters of a module's `format_time`.
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::times::in_module;
use crate::spl::time::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{is_format, lettered, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

/// Whether a letter after a `%` is one of a module's by itself.
spec fn is_letter(c: char) -> bool {
    ||| c == '%' || c == 'Y' || c == 'y' || c == 'm' || c == 'd' || c == 'H' || c == 'I'
    ||| c == 'M' || c == 'S' || c == 'p' || c == 'B' || c == 'b' || c == 'z' || c == 'F'
    ||| c == 'T' || c == 'R' || c == 'D' || c == 'e' || c == 'A' || c == 'a' || c == 'j'
    ||| c == 'u' || c == 'w' || c == 'U' || c == 'W'
}

/// Whether a text before another leaves it a format or none, as it was.
#[verifier::opaque]
spec fn passes(front: Text) -> bool {
    forall|rest: Text| (#[trigger] pieces(front + rest) is Some) == (pieces(rest) is Some)
}

/// Two such texts are one.
proof fn lemma_both_pass(a: Text, b: Text)
    requires
        passes(a),
        passes(b),
    ensures
        passes(a + b),
{
    reveal(passes);
    assert forall|rest: Text|
        (#[trigger] pieces((a + b) + rest) is Some) == (pieces(rest) is Some) by {
        assert((a + b) + rest =~= a + (b + rest));
        assert((pieces(a + (b + rest)) is Some) == (pieces(b + rest) is Some));
    }
}

/// Whether this is one part of a format: a character that stands for itself, a letter behind a
/// `%`, one that takes no zero in front, or the digits of a second.
spec fn is_part(a: Text) -> bool {
    ||| a.len() == 1 && a[0] != '%'
    ||| a.len() == 2 && a[0] == '%' && is_letter(a[1])
    ||| a.len() == 3 && a[0] == '%' && a[1] == '-' && (a[2] == 'm' || a[2] == 'd' || a[2] == 'H'
        || a[2] == 'I')
    ||| a.len() == 3 && a[0] == '%' && (a[1] == '3' || a[1] == '6') && a[2] == 'f'
}

/// Such a part leaves what follows as it was.
proof fn lemma_part_passes(a: Text)
    requires
        is_part(a),
    ensures
        passes(a),
{
    reveal(passes);
    assert forall|rest: Text| (#[trigger] pieces(a + rest) is Some) == (pieces(rest) is Some) by {
        reveal_with_fuel(opentide_semantics::dated::pieces, 1);
        let all = a + rest;
        assert(all.skip(a.len() as int) =~= rest);
        assert(all[0] == a[0]);
        if a.len() > 1 {
            let behind = all.skip(1);
            assert(behind[0] == a[1]);
            assert(a.len() == 3 ==> behind[1] == a[2]);
            assert(lettered(behind) matches Some((_, many)) && many == a.len() - 1);
        }
    }
}

/// So does nothing at all.
proof fn lemma_nothing_passes()
    ensures
        passes(Seq::empty()),
{
    reveal(passes);
    assert forall|rest: Text|
        (#[trigger] pieces(Seq::<char>::empty() + rest) is Some) == (pieces(rest) is Some) by {
        assert(Seq::<char>::empty() + rest =~= rest);
    }
}

/// The three zeros behind the digits of a second.
proof fn lemma_zeros_pass()
    ensures
        passes("%6f000"@),
{
    reveal_strlit("%6f000");
    lemma_part_passes(seq!['0']);
    lemma_part_passes(seq!['%', '6', 'f']);
    lemma_both_pass(seq!['%', '6', 'f'], seq!['0']);
    assert(seq!['%', '6', 'f'] + seq!['0'] =~= seq!['%', '6', 'f', '0']);
    lemma_both_pass(seq!['%', '6', 'f', '0'], seq!['0']);
    assert(seq!['%', '6', 'f', '0'] + seq!['0'] =~= seq!['%', '6', 'f', '0', '0']);
    lemma_both_pass(seq!['%', '6', 'f', '0', '0'], seq!['0']);
    assert(seq!['%', '6', 'f', '0', '0'] + seq!['0'] =~= "%6f000"@);
}

/// The first character is the same in the module's letters.
proof fn lemma_first_same(s: Text)
    ensures
        s.len() == 0 <==> in_module(s).len() == 0,
        s.len() > 0 ==> in_module(s)[0] == s[0],
{
    reveal_with_fuel(in_module, 1);
    reveal_strlit("%3f");
    reveal_strlit("%6f");
    reveal_strlit("%6f000");
}

/// A `%` with nothing that a module knows behind it.
spec fn is_unknown(s: Text) -> bool {
    &&& s.len() > 0 && s[0] == '%'
    &&& s.len() > 1 ==> {
        let c = s[1];
        &&& !is_letter(c) && c != 'Q'
        &&& c == '3' || c == '6' || c == '9' ==> s.len() == 2 || s[2] != 'N' && s[2] != 'Q' && s[2]
            != 'f'
        &&& c == '-' ==> s.len() == 2 || s[2] != 'm' && s[2] != 'd' && s[2] != 'H' && s[2] != 'I'
    }
}

/// It is no format.
proof fn lemma_unknown(s: Text)
    requires
        is_unknown(s),
    ensures
        pieces(in_module(s)) is None,
{
    reveal_with_fuel(in_module, 1);
    reveal_with_fuel(opentide_semantics::dated::pieces, 1);
    let made = in_module(s);
    if s.len() == 1 {
        assert(s.skip(1) =~= Seq::<char>::empty());
        assert(in_module(Seq::empty()) =~= Seq::<char>::empty());
        assert(made =~= seq!['%']);
        assert(made.skip(1) =~= Seq::<char>::empty());
    } else {
        let rest = in_module(s.skip(2));
        lemma_first_same(s.skip(2));
        assert(made == s.take(2) + rest);
        assert(made.skip(1) =~= seq![s[1]] + rest);
        assert(lettered(made.skip(1)) is None);
    }
}

} // verus!

/// Whether a letter after a `%` is one of a module's by itself.
#[verus_spec(r => ensures r == is_letter(of))]
fn is_known(of: char) -> bool {
    matches!(
        of,
        '%' | 'Y'
            | 'y'
            | 'm'
            | 'd'
            | 'H'
            | 'I'
            | 'M'
            | 'S'
            | 'p'
            | 'B'
            | 'b'
            | 'z'
            | 'F'
            | 'T'
            | 'R'
            | 'D'
            | 'e'
            | 'A'
            | 'a'
            | 'j'
            | 'u'
            | 'w'
            | 'U'
            | 'W'
    )
}

/// What a `%` and the letters behind it are in a module, and how many characters they were.
#[verus_spec(r =>
    requires
        at < of@.len(),
        of@[at as int] == '%',
    ensures
        ({
            let s = of@.skip(at as int);
            match r {
                Some((made, many)) => {
                    &&& 0 < many <= of@.len() - at
                    &&& passes(made@)
                    &&& in_module(s) == made@ + in_module(s.skip(many as int))
                },
                None => is_unknown(s),
            }
        }),
)]
fn one_letter(of: &[char], at: usize) -> Option<(String, usize)> {
    let many = of.len() - at;
    proof_decl! { let ghost s = of@.skip(at as int); }
    proof! {
        reveal_with_fuel(in_module, 2);
        reveal_strlit("%3f");
        reveal_strlit("%6f");
        reveal_strlit("%6f000");
        lemma_zeros_pass();
        lemma_part_passes(seq!['%', '3', 'f']);
        lemma_part_passes(seq!['%', '6', 'f']);
        assert("%3f"@ =~= seq!['%', '3', 'f']);
        assert("%6f"@ =~= seq!['%', '6', 'f']);
    }
    if many < 2 {
        return None;
    }
    let letter = of[at + 1];
    proof! { assert(s[1] == letter); }
    if letter == 'Q' {
        return Some(("%3f".to_owned(), 2));
    }
    if is_known(letter) {
        let mut made = String::new();
        made.push('%');
        made.push(letter);
        proof! {
            lemma_part_passes(seq!['%', letter]);
            assert(made@ =~= seq!['%', letter]);
            assert(s.take(2) =~= seq!['%', letter]);
        }
        return Some((made, 2));
    }
    if many < 3 {
        return None;
    }
    let next = of[at + 2];
    proof! {
        assert(s[2] == next);
        assert(s.skip(2).skip(1) =~= s.skip(3));
        assert(s.skip(2)[0] == next);
        assert(s.take(2) + (seq![next] + in_module(s.skip(3))) =~= seq!['%', letter, next] + in_module(s.skip(3)));
    }
    if letter == '-' && (next == 'm' || next == 'd' || next == 'H' || next == 'I') {
        let mut made = String::new();
        made.push('%');
        made.push('-');
        made.push(next);
        proof! {
            lemma_part_passes(seq!['%', '-', next]);
            assert(made@ =~= seq!['%', '-', next]);
        }
        return Some((made, 3));
    }
    if next == 'N' || next == 'Q' || next == 'f' {
        if letter == '3' {
            return Some(("%3f".to_owned(), 3));
        }
        if letter == '6' {
            return Some(("%6f".to_owned(), 3));
        }
        if letter == '9' {
            return Some(("%6f000".to_owned(), 3));
        }
    }
    None
}

/// A format in the module's letters; none where it has a letter that the module has not, and
/// where nothing is written, as no module has such a format.
#[verus_spec(r =>
    ensures
        r matches Some(made) ==> made@ == in_module(of@) && is_format(made@),
        r is None ==> of@.len() == 0 || !is_format(in_module(of@)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )
)]
pub(in crate::spl) fn format_of(of: &str) -> Option<String> {
    proof! { reveal(is_format); }
    let all = characters(of);
    if all.is_empty() {
        return None;
    }
    let mut out = String::new();
    let mut at = 0;
    proof! {
        lemma_nothing_passes();
        assert(all@.skip(0) =~= of@);
        assert(out@ + in_module(of@) =~= in_module(of@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            all@ == of@,
            passes(out@),
            in_module(of@) == out@ + in_module(all@.skip(at as int)),
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        let c = all[at];
        proof_decl! { let ghost s = all@.skip(at as int); }
        proof_decl! { let ghost before = out@; }
        proof! { assert(s[0] == c); }
        if c == '%' {
            let Some((made, many)) = one_letter(&all, at) else {
                proof! {
                    lemma_unknown(s);
                    reveal(passes);
                    reveal(is_format);
                }
                return None;
            };
            out.push_str(&made);
            proof! {
                lemma_both_pass(before, made@);
                assert(s.skip(many as int) =~= all@.skip(at + many));
                assert(before + (made@ + in_module(s.skip(many as int))) =~= (before + made@) + in_module(s.skip(many as int)));
            }
            at += many;
        } else {
            out.push(c);
            proof! {
                lemma_part_passes(seq![c]);
                lemma_both_pass(before, seq![c]);
                reveal_with_fuel(in_module, 1);
                assert(out@ =~= before + seq![c]);
                assert(s.skip(1) =~= all@.skip(at + 1));
                assert(before + (seq![c] + in_module(s.skip(1))) =~= (before + seq![c]) + in_module(s.skip(1)));
            }
            at += 1;
        }
    }
    proof! {
        assert(all@.skip(at as int) =~= Seq::<char>::empty());
        assert(in_module(Seq::empty()) =~= Seq::<char>::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
        reveal(passes);
        reveal(is_format);
        reveal_with_fuel(opentide_semantics::dated::pieces, 1);
        assert(pieces(Seq::empty()) is Some);
    }
    Some(out)
}
