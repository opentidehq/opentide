//! A text written around another one: a rule's query with what its exclusions add
//! (#4741). It remembers whose each byte is, so that a place in the whole is given
//! as a place in the query, or as the entry that added it.
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`):
//!
//! - **The pieces are true** (`honest`, a type invariant): they are in order, apart
//!   and inside the text, and the bytes of each piece of the query are the query's
//!   own, at the place the piece says.
//! - **[`place`] keeps what is read**: where it answers a place in the query, the
//!   query has there exactly the bytes that the whole has at the place asked
//!   (`lemma_place_reads`). It answers an entry only for what is all that entry's.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8, encode_utf8_concat};

use crate::text::cut;

/// Whose a piece of the text is.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Whose {
    /// The query's, whose bytes start here in it.
    Query(usize),
    /// An entry's, by its number.
    Entry(usize),
}

/// A piece of the text. What is in none is what joins them.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Piece {
    /// Where it starts, in bytes.
    pub start: usize,
    /// Where it ends.
    pub end: usize,
    /// Whose it is.
    pub of: Whose,
}

/// What a place in the text is a place of.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Place {
    /// These bytes of the query.
    Query(usize, usize),
    /// A part of what this entry adds, or all of it.
    Entry(usize),
    /// Neither: it has something of several pieces, or of what joins them.
    Across,
}

verus! {

/// The pieces are in order, apart, and inside a text of `len` bytes.
pub open spec fn apart(pieces: Seq<Piece>, len: int) -> bool {
    &&& forall|i: int|
        0 <= i < pieces.len() ==> (#[trigger] pieces[i]).start <= pieces[i].end && pieces[i].end
            <= len
    &&& forall|i: int, j: int|
        0 <= i < j < pieces.len() ==> (#[trigger] pieces[i]).end <= (#[trigger] pieces[j]).start
}

/// A piece of the query has the query's own bytes.
pub open spec fn true_to(piece: Piece, text: Seq<u8>, query: Seq<u8>) -> bool {
    piece.of matches Whose::Query(from) ==> from + (piece.end - piece.start) <= query.len()
        && text.subrange(piece.start as int, piece.end as int) == query.subrange(
        from as int,
        from + (piece.end - piece.start),
    )
}

/// The pieces of `text` are apart, and those of the query true.
pub open spec fn honest(pieces: Seq<Piece>, text: Seq<u8>, query: Seq<u8>) -> bool {
    &&& apart(pieces, text.len() as int)
    &&& forall|i: int| 0 <= i < pieces.len() ==> true_to(#[trigger] pieces[i], text, query)
}

/// `piece` holds the bytes from `start` to `end`.
pub open spec fn holds(piece: Piece, start: usize, end: usize) -> bool {
    piece.start <= start && start <= end && end <= piece.end
}

/// The piece that `part`, written next, is.
pub open spec fn next_piece(of_text: Stitched<'_>, part: Seq<char>, of: Whose) -> Piece {
    let start = encode_utf8(of_text.text_view()).len();
    Piece { start: start as usize, end: (start + encode_utf8(part).len()) as usize, of }
}

/// A text that grows keeps its pieces true.
proof fn lemma_grown(pieces: Seq<Piece>, text: Seq<u8>, more: Seq<u8>, query: Seq<u8>)
    requires
        honest(pieces, text, query),
    ensures
        honest(pieces, text + more, query),
{
    assert forall|i: int| 0 <= i < pieces.len() implies true_to(
        #[trigger] pieces[i],
        text + more,
        query,
    ) by {
        let p = pieces[i];
        assert(true_to(p, text, query));
        assert((text + more).subrange(p.start as int, p.end as int) =~= text.subrange(
            p.start as int,
            p.end as int,
        ));
    }
}

/// Where [`place`] answers a place in the query, the query reads there what the
/// text reads at the place asked.
pub proof fn lemma_place_reads(
    pieces: Seq<Piece>,
    text: Seq<u8>,
    query: Seq<u8>,
    i: int,
    from: usize,
    start: usize,
    end: usize,
)
    requires
        honest(pieces, text, query),
        0 <= i < pieces.len(),
        pieces[i].of == Whose::Query(from),
        holds(pieces[i], start, end),
    ensures
        from + (end - pieces[i].start) <= query.len(),
        text.subrange(start as int, end as int) == query.subrange(
            from + (start - pieces[i].start),
            from + (end - pieces[i].start),
        ),
{
    let p = pieces[i];
    assert(true_to(p, text, query));
    let of_text = text.subrange(p.start as int, p.end as int);
    let of_query = query.subrange(from as int, from + (p.end - p.start));
    assert(of_text == of_query);
    assert(text.subrange(start as int, end as int) =~= of_text.subrange(
        start - p.start,
        end - p.start,
    ));
    assert(query.subrange(from + (start - p.start), from + (end - p.start)) =~= of_query.subrange(
        start - p.start,
        end - p.start,
    ));
}

} // verus!

/// A query, and the text being written around it.
#[verus_verify]
#[derive(Debug)]
pub struct Stitched<'q> {
    query: &'q str,
    text: String,
    pieces: Vec<Piece>,
}

verus! {

#[expect(
    clippy::elidable_lifetime_names,
    reason = "Verus takes a type invariant only where the lifetime has a name"
)]
impl<'q> Stitched<'q> {
    /// The text so far.
    pub closed spec fn text_view(&self) -> Seq<char> {
        self.text@
    }

    /// The query.
    pub closed spec fn query_view(&self) -> Seq<char> {
        self.query@
    }

    /// The pieces so far.
    pub closed spec fn pieces_view(&self) -> Seq<Piece> {
        self.pieces@
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        honest(self.pieces@, encode_utf8(self.text@), encode_utf8(self.query@))
    }
}

} // verus!

#[verus_verify]
impl<'q> Stitched<'q> {
    /// Nothing yet, around `query`.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.text_view() == Seq::<char>::empty(),
            r.query_view() == query@,
            r.pieces_view().len() == 0,
    )]
    pub fn around(query: &'q str) -> Self {
        Self {
            query,
            text: String::new(),
            pieces: Vec::new(),
        }
    }

    /// `more`, which is neither the query's nor an entry's.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.text_view() == self.text_view() + more@,
            r.query_view() == self.query_view(),
            r.pieces_view() == self.pieces_view(),
    )]
    pub fn glue(self, more: &str) -> Self {
        proof! {
            use_type_invariant(&self);
            encode_utf8_concat(self.text@, more@);
            lemma_grown(self.pieces@, encode_utf8(self.text@), encode_utf8(more@), encode_utf8(
                self.query@,
            ));
        }
        let mut text = self.text;
        text.push_str(more);
        Self {
            query: self.query,
            text,
            pieces: self.pieces,
        }
    }

    /// The bytes of the query from `from` to `to`, two of its char boundaries.
    #[must_use]
    #[verus_spec(r =>
        requires
            from <= to <= encode_utf8(self.query_view()).len(),
            vstd::utf8::is_char_boundary(encode_utf8(self.query_view()), from as int),
            vstd::utf8::is_char_boundary(encode_utf8(self.query_view()), to as int),
        ensures
            encode_utf8(r.text_view()) == encode_utf8(self.text_view()) + encode_utf8(
                self.query_view(),
            ).subrange(from as int, to as int),
            r.query_view() == self.query_view(),
            r.pieces_view().len() == self.pieces_view().len() + 1,
            r.pieces_view().drop_last() == self.pieces_view(),
            r.pieces_view().last().of == Whose::Query(from),
    )]
    pub fn query(self, from: usize, to: usize) -> Self {
        let part = cut(self.query, from, to);
        self.piece(part, Whose::Query(from))
    }

    /// The query, all of it.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.text_view() == self.text_view() + self.query_view(),
            r.query_view() == self.query_view(),
            r.pieces_view() == self.pieces_view().push(
                next_piece(self, self.query_view(), Whose::Query(0)),
            ),
    )]
    pub fn whole(self) -> Self {
        let query = self.query;
        proof! {
            let bytes = encode_utf8(query@);
            assert(bytes.subrange(0, bytes.len() as int) =~= bytes);
        }
        self.piece(query, Whose::Query(0))
    }

    /// `text`, which the entry with this number adds.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.text_view() == self.text_view() + text@,
            r.query_view() == self.query_view(),
            r.pieces_view() == self.pieces_view().push(next_piece(self, text@, Whose::Entry(entry))),
    )]
    pub fn entry(self, entry: usize, text: &str) -> Self {
        self.piece(text, Whose::Entry(entry))
    }

    #[verus_spec(r =>
        requires
            of matches Whose::Query(from) ==> from + encode_utf8(part@).len() <= encode_utf8(
                self.query_view(),
            ).len() && encode_utf8(part@) == encode_utf8(self.query_view()).subrange(
                from as int,
                from + encode_utf8(part@).len(),
            ),
        ensures
            r.text_view() == self.text_view() + part@,
            encode_utf8(r.text_view()) == encode_utf8(self.text_view()) + encode_utf8(part@),
            r.query_view() == self.query_view(),
            r.pieces_view() == self.pieces_view().push(next_piece(self, part@, of)),
    )]
    fn piece(self, part: &str, of: Whose) -> Self {
        proof! {
            use_type_invariant(&self);
            encode_utf8_concat(self.text@, part@);
            lemma_grown(self.pieces@, encode_utf8(self.text@), encode_utf8(part@), encode_utf8(
                self.query@,
            ));
        }
        let mut text = self.text;
        let mut pieces = self.pieces;
        proof_decl! { let ghost before = text@; }
        proof_decl! { let ghost held = pieces@; }
        let start = bytes_of(text.as_str());
        text.push_str(part);
        let end = bytes_of(text.as_str());
        let one = Piece { start, end, of };
        pieces.push(one);
        proof! {
            let whole = encode_utf8(text@);
            assert(whole.subrange(start as int, end as int) =~= encode_utf8(part@));
            assert(true_to(one, whole, encode_utf8(self.query@)));
            assert forall|i: int| 0 <= i < pieces@.len() implies true_to(
                #[trigger] pieces@[i],
                whole,
                encode_utf8(self.query@),
            ) by {
                if i < held.len() {
                    assert(pieces@[i] == held[i]);
                }
            }
            assert(apart(pieces@, whole.len() as int)) by {
                assert forall|i: int, j: int| 0 <= i < j < pieces@.len() implies (
                #[trigger] pieces@[i]).end <= (#[trigger] pieces@[j]).start by {
                    assert(pieces@[i] == held[i]);
                    if j < held.len() {
                        assert(pieces@[j] == held[j]);
                    }
                }
            }
        }
        Self {
            query: self.query,
            text,
            pieces,
        }
    }

    /// The text, and its pieces.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.0@ == self.text_view(),
            r.1@ == self.pieces_view(),
            honest(r.1@, encode_utf8(r.0@), encode_utf8(self.query_view())),
    )]
    pub fn done(self) -> (String, Vec<Piece>) {
        proof! {
            use_type_invariant(&self);
        }
        (self.text, self.pieces)
    }
}

/// The length of a text in bytes.
#[verus_spec(r => ensures r == encode_utf8(text@).len())]
fn bytes_of(text: &str) -> usize {
    #[expect(
        clippy::needless_as_bytes,
        reason = "`text.len()` has no exact spec in vstd, the slice's does"
    )]
    text.as_bytes().len()
}

/// What the bytes from `start` to `end` of a text with these pieces are. A place
/// of no bytes between two pieces is the first one's.
#[must_use]
#[verus_spec(r =>
    ensures
        match r {
            Place::Query(a, b) => exists|i: int|
                0 <= i < pieces@.len() && holds(#[trigger] pieces@[i], start, end) && match pieces@[i].of {
                    Whose::Query(from) => a == from + (start - pieces@[i].start) && b == from + (end
                        - pieces@[i].start),
                    Whose::Entry(_) => false,
                },
            Place::Entry(n) => exists|i: int|
                0 <= i < pieces@.len() && holds(#[trigger] pieces@[i], start, end) && pieces@[i].of
                    == Whose::Entry(n),
            Place::Across => forall|i: int|
                0 <= i < pieces@.len() && holds(#[trigger] pieces@[i], start, end) ==> (
                pieces@[i].of matches Whose::Query(from) && from + (end - pieces@[i].start)
                    > usize::MAX),
        },
)]
pub fn place(pieces: &[Piece], start: usize, end: usize) -> Place {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces@.len(),
            forall|k: int|
                0 <= k < i && holds(#[trigger] pieces@[k], start, end) ==> (pieces@[k].of matches
                    Whose::Query(from) && from + (end - pieces@[k].start) > usize::MAX),
        decreases pieces@.len() - i,
    ))]
    while i < pieces.len() {
        let one = pieces[i];
        if one.start <= start && start <= end && end <= one.end {
            proof! { assert(holds(pieces@[i as int], start, end)); }
            match one.of {
                Whose::Entry(n) => return Place::Entry(n),
                Whose::Query(from) => {
                    if let Some(last) = from.checked_add(end - one.start) {
                        return Place::Query(from + (start - one.start), last);
                    }
                }
            }
        }
        i += 1;
    }
    Place::Across
}

#[cfg(test)]
mod tests {
    use super::{Piece, Place, Stitched, Whose, place};

    #[test]
    fn a_place_is_the_query_s_an_entry_s_or_across() {
        let query = "  é = 1  ";
        let (text, pieces) = Stitched::around(query)
            .glue("(")
            .query(2, 8)
            .glue(") AND NOT (")
            .entry(0, "(b)")
            .glue(" OR ")
            .entry(1, "(c)")
            .glue(")")
            .done();
        assert_eq!(text, "(é = 1) AND NOT ((b) OR (c))");
        let at = |part: &str| {
            let start = text.find(part).unwrap_or_else(|| panic!("{part}"));
            place(&pieces, start, start + part.len())
        };
        assert_eq!(at("é = 1"), Place::Query(2, 8));
        assert_eq!(query.get(7..8), Some("1"));
        assert_eq!(at("1"), Place::Query(7, 8));
        assert_eq!(at("b"), Place::Entry(0));
        assert_eq!(at("(b)"), Place::Entry(0));
        assert_eq!(at("(c)"), Place::Entry(1));
        assert_eq!(at("NOT"), Place::Across);
        assert_eq!(at("(b) OR (c)"), Place::Across);
        assert_eq!(at(&text), Place::Across);
        // A place that runs backwards is nobody's.
        assert_eq!(place(&pieces, 5, 4), Place::Across);
    }

    /// Between two pieces that touch, a place of no bytes is the first one's.
    #[test]
    fn an_empty_place_between_two_pieces_is_the_first_one_s() {
        let (_, pieces) = Stitched::around("ab").entry(3, "x").query(0, 2).done();
        assert_eq!(place(&pieces, 1, 1), Place::Entry(3));
        assert_eq!(place(&pieces, 1, 2), Place::Query(0, 1));
        assert_eq!(place(&pieces, 3, 3), Place::Query(2, 2));
        assert_eq!(place(&pieces, 4, 4), Place::Across);
    }

    /// Pieces made by hand can say what no text has: no overflow then.
    #[test]
    fn a_piece_past_every_text_has_no_place() {
        let far = Piece {
            start: 0,
            end: 9,
            of: Whose::Query(usize::MAX - 1),
        };
        assert_eq!(
            place(&[far], 0, 1),
            Place::Query(usize::MAX - 1, usize::MAX)
        );
        assert_eq!(place(&[far], 0, 2), Place::Across);
    }
}
