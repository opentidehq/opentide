//! The names that a query's text has, as
//! [`super::stages::named::query_name`] says, but those of LogScale's own fields,
//! which are every name that begins with `@` or `#`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::names::texts_of;
use super::names::{chars_of, text_of};
#[cfg(verus_keep_ghost)]
use super::stages::named::{breaks, is_piece, piece_of};

verus! {

fn cuts(way: u8, c: char) -> (r: bool)
    requires
        way <= 2,
    ensures
        r == breaks(way as int, c),
{
    if way == 2 {
        return c == '"';
    }
    let word = c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '(' || c == ')' || c == ','
        || c == '=' || c == '|' || c == '!' || c == '<' || c == '>' || c == ';' || c == '"' || c
        == '\'' || c == '{' || c == '}';
    if way == 0 {
        word
    } else {
        word || c == '+' || c == '-' || c == '*' || c == '/' || c == '.' || c == ':' || c == '['
            || c == ']'
    }
}

} // verus!

verus! {

/// Whether every piece that ends before `end` is among some names.
spec fn has_ended(s: Seq<char>, way: int, end: int, all: Seq<String>) -> bool {
    forall|a: int, b: int| #[trigger]
        is_piece(s, way, a, b) && b < end ==> texts_of(all).contains(s.subrange(a, b))
}

proof fn lemma_kept(all: Seq<String>, one: String)
    ensures
        texts_of(all.push(one)).contains(one@),
        forall|x: Seq<char>| #[trigger]
            texts_of(all).contains(x) ==> texts_of(all.push(one)).contains(x),
{
    let more = texts_of(all.push(one));
    assert(more =~= texts_of(all).push(one@));
    assert(more[all.len() as int] == one@);
    assert forall|x: Seq<char>| #[trigger] texts_of(all).contains(x) implies more.contains(x) by {
        let i = choose|i: int| 0 <= i < texts_of(all).len() && texts_of(all)[i] == x;
        assert(more[i] == x);
    }
}

} // verus!

/// Adds the pieces of one way of cutting a text.
#[verus_spec(
    requires
        way <= 2,
    ensures
        forall|x: Seq<char>| #[trigger] texts_of(old(all)@).contains(x) ==> texts_of(final(all)@).contains(x),
        forall|x: Seq<char>| #[trigger] piece_of(text@, way as int, x) ==> texts_of(final(all)@).contains(x),
)]
fn cut(text: &[char], way: u8, all: &mut Vec<String>) {
    proof_decl! { let ghost was = all@; }
    let n = text.len();
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            way <= 2,
            n == text@.len(),
            start <= i <= n,
            start == 0 || breaks(way as int, text@[start - 1]),
            forall|k: int| start <= k < i ==> !breaks(way as int, #[trigger] text@[k]),
            has_ended(text@, way as int, i as int, all@),
            forall|x: Seq<char>| #[trigger] texts_of(was).contains(x) ==> texts_of(all@).contains(x),
        decreases n - i,
    ))]
    while i < n {
        if cuts(way, text[i]) {
            proof_decl! { let ghost before = all@; }
            if start < i {
                let one = text_of(text, start, i);
                proof! { lemma_kept(all@, one); }
                all.push(one);
            }
            proof! {
                assert forall|a: int, b: int|
                    #[trigger] is_piece(text@, way as int, a, b) && b < i + 1 implies texts_of(all@).contains(text@.subrange(a, b)) by {
                    if b < i {
                        assert(texts_of(before).contains(text@.subrange(a, b)));
                    } else {
                        assert(a == start) by {
                            if a < start {
                                assert(!breaks(way as int, text@[start - 1]));
                            }
                            if start < a {
                                assert(!breaks(way as int, text@[a - 1]));
                            }
                        }
                    }
                }
            }
            start = i + 1;
        } else {
            proof! {
                assert forall|a: int, b: int|
                    #[trigger] is_piece(text@, way as int, a, b) && b < i + 1 implies texts_of(all@).contains(text@.subrange(a, b)) by {
                    assert(b != i);
                }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost before = all@; }
    if start < n {
        let one = text_of(text, start, n);
        proof! { lemma_kept(all@, one); }
        all.push(one);
    }
    proof! {
        assert forall|x: Seq<char>| #[trigger] piece_of(text@, way as int, x) implies texts_of(all@).contains(x) by {
            let (a, b) = choose|a: int, b: int| #[trigger] is_piece(text@, way as int, a, b) && x == text@.subrange(a, b);
            if b < n {
                assert(texts_of(before).contains(x));
            } else {
                assert(a == start) by {
                    if a < start {
                        assert(!breaks(way as int, text@[start - 1]));
                    }
                    if start < a {
                        assert(!breaks(way as int, text@[a - 1]));
                    }
                }
            }
        }
    }
}

/// The names that a query's text has, some more than once.
#[verus_spec(r =>
    ensures
        forall|way: int, x: Seq<char>| 0 <= way <= 2 && #[trigger] piece_of(query@, way, x) ==> texts_of(r@).contains(x),
)]
pub(super) fn query_words(query: &str) -> Vec<String> {
    let text = chars_of(query);
    let mut all = Vec::new();
    cut(&text, 0, &mut all);
    cut(&text, 1, &mut all);
    cut(&text, 2, &mut all);
    all
}
