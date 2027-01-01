//! The match of a pattern of `parse` (#5243): KQL says it of its pieces, each column and `*`
//! as short as can be, and the lowering writes one regular expression. What the expression
//! finds first is that match.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{self, Env, Fate, Scope, Stop, taken_if};
use opentide_semantics::function::{group_text, numbered_group};
use opentide_semantics::lazy::{
    Bit, Kind, Must, bit_text, body, ends_solid, escaped, has_solid, held, holds_parts, is_first,
    is_group, lazy_text, lemma_captured, lemma_matched, longer_first, meets, number_of_bit,
    reaches, sign_of, sooner,
};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::test::{compare, conversion, lemma_compared_plain, on_texts, test};
use opentide_semantics::text::{Asks, regex_matches};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::{Case, Dialect, Elements, Span};
use vstd::prelude::*;

use super::meaning::tables::parsed::{
    allowed_there, before, begins_first, covers_all, ends_in_no_space_character, has_match,
    has_no_space_character, is_cut, is_match, is_scanned, is_split, may_stop,
    must_end_without_space, must_have_no_space, reads, scanned_type, texts_from, typed_fit,
};
use super::meaning::texts::text_of as meant;
use super::sure::{all_covered, is_sure, lemma_sure_tests};
use super::texts::first_group;
use super::texts::reads::{lemma_single, lemma_text_worth};
use super::tree::Piece;
use super::types::Type;
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::{Reads as _, case_says, compares, each, op_says, says_term};
use crate::told::exact::{May, may_be};
use crate::told::outcomes::drafts::{
    lemma_usual_test_may_be, lemma_wider_may_be, lemma_wider_worth_any, usual_test,
};
use crate::told::outcomes::{Comes, compared, drawn, in_order, just, tried, worth_any};

verus! {

// ------------------------------------------------------------------ the pattern
/// Whether a piece is a text, a `*` or a column of a text.
pub(in crate::kql) open spec fn is_plain(of: Piece) -> bool {
    match of {
        Piece::Skip | Piece::Text(_) => true,
        Piece::Column(_, read, declared) => read == Type::Str && declared == Type::Str,
        Piece::Unread => false,
    }
}

/// Whether each of some pieces is.
pub(in crate::kql) open spec fn all_plain(parts: Seq<Piece>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> is_plain(#[trigger] parts[i])
}

/// What a piece is of a regular expression.
/// `must` is what a column has to be.
pub(in crate::kql) open spec fn bit_of(of: Piece, must: Must) -> Bit {
    match of {
        Piece::Text(t) => Bit::Letters(t@),
        Piece::Column(..) => Bit::Held(must),
        _ => Bit::Any,
    }
}

/// The same of the piece at `i`, which what stands behind it shapes.
pub(in crate::kql) open spec fn bit_at(parts: Seq<Piece>, i: int) -> Bit {
    bit_of(parts[i], must_of(parts, i))
}

/// What the text of the piece at `i` has to be, as the expression has it.
pub(in crate::kql) open spec fn must_of(parts: Seq<Piece>, i: int) -> Must {
    if must_end_without_space(parts, i) {
        Must::EndsSolid
    } else if must_have_no_space(parts, i) {
        Must::HasSolid
    } else {
        Must::Any
    }
}

pub(in crate::kql) open spec fn bits_of(parts: Seq<Piece>) -> Seq<Bit> {
    Seq::new(parts.len(), |i: int| bit_at(parts, i))
}

/// Whether the match may begin anywhere: a text is first.
pub(in crate::kql) open spec fn is_sought(parts: Seq<Piece>) -> bool {
    parts.len() > 0 && parts[0] is Text
}

/// The whole expression: a text that is first may stand behind anything.
pub(in crate::kql) open spec fn all_bits(parts: Seq<Piece>) -> Seq<Bit> {
    if is_sought(parts) {
        seq![Bit::Any] + bits_of(parts)
    } else {
        bits_of(parts)
    }
}

/// What is written of it when the first `n` pieces are.
pub(in crate::kql) open spec fn first_bits(parts: Seq<Piece>, n: int) -> Seq<Bit> {
    if n == 0 {
        Seq::empty()
    } else if is_sought(parts) {
        all_bits(parts).take(n + 1)
    } else {
        all_bits(parts).take(n)
    }
}

/// Whether the match has to come to the end of the text.
pub(in crate::kql) open spec fn is_closed(parts: Seq<Piece>) -> bool {
    !may_stop(parts)
}

/// The types whose columns the pattern scans.
pub(in crate::kql) open spec fn covered_type(ty: Type) -> bool {
    ty == Type::Int || ty == Type::Long || ty == Type::Bool || ty == Type::Guid || ty == Type::Real
}

/// The token of such a type.
pub(in crate::kql) open spec fn kind_of(ty: Type) -> Kind {
    if ty == Type::Bool {
        Kind::Bool
    } else if ty == Type::Guid {
        Kind::Guid
    } else if ty == Type::Real {
        Kind::Real
    } else {
        Kind::Whole
    }
}

/// Whether white space may stand before the token of the column at `i`.
pub(in crate::kql) open spec fn has_blank(parts: Seq<Piece>, i: int) -> bool {
    parts[i] matches Piece::Column(_, ty, _) && ty != Type::Guid
}

/// The same of behind it.
pub(in crate::kql) open spec fn has_gap(parts: Seq<Piece>, i: int) -> bool {
    parts[i] matches Piece::Column(_, ty, _) && !(ty == Type::Guid && i + 1 == parts.len())
}

/// The bits of the piece at `i`.
pub(in crate::kql) open spec fn piece_bits(parts: Seq<Piece>, i: int) -> Seq<Bit> {
    match parts[i] {
        Piece::Text(t) => seq![Bit::Letters(t@)],
        Piece::Column(_, ty, _) => if covered_type(ty) {
            (if has_blank(parts, i) {
                seq![Bit::Blank]
            } else {
                Seq::empty()
            }) + seq![Bit::Token(kind_of(ty))] + (if has_gap(parts, i) {
                seq![Bit::Gap(texts_from(parts, i + 1) == seq![' '])]
            } else {
                Seq::empty()
            })
        } else {
            seq![Bit::Held(must_of(parts, i))]
        },
        _ => seq![Bit::Any],
    }
}

/// The bits of the pieces from `i` on.
pub(in crate::kql) open spec fn bits_from(parts: Seq<Piece>, i: int) -> Seq<Bit>
    decreases parts.len() - i,
{
    if 0 <= i < parts.len() {
        piece_bits(parts, i) + bits_from(parts, i + 1)
    } else {
        Seq::empty()
    }
}

/// The whole expression. Of `string` columns alone it is [`all_bits`].
pub(in crate::kql) open spec fn scan_bits(parts: Seq<Piece>) -> Seq<Bit> {
    if is_sought(parts) {
        seq![Bit::Any] + bits_from(parts, 0)
    } else {
        bits_from(parts, 0)
    }
}

/// Of a pattern with no typed column there is one bit a piece.
proof fn lemma_plain_from(parts: Seq<Piece>, i: int)
    requires
        all_plain(parts),
        0 <= i <= parts.len(),
    ensures
        bits_from(parts, i) == bits_of(parts).skip(i),
    decreases parts.len() - i,
{
    if i < parts.len() {
        lemma_plain_from(parts, i + 1);
        assert(is_plain(parts[i]));
        assert(piece_bits(parts, i) =~= seq![bit_at(parts, i)]);
        assert(bits_from(parts, i) =~= bits_of(parts).skip(i));
    } else {
        assert(bits_from(parts, i) =~= bits_of(parts).skip(i));
    }
}

pub(in crate::kql) proof fn lemma_plain_bits(parts: Seq<Piece>)
    requires
        all_plain(parts),
    ensures
        scan_bits(parts) == all_bits(parts),
{
    lemma_plain_from(parts, 0);
    assert(bits_of(parts).skip(0) =~= bits_of(parts));
}

pub(in crate::kql) open spec fn pattern_of(parts: Seq<Piece>) -> Text {
    lazy_text(scan_bits(parts), is_closed(parts))
}

/// The columns that some pieces name, in turn.
pub(in crate::kql) open spec fn named(parts: Seq<Piece>) -> Seq<Text>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else {
        let less = named(parts.drop_last());
        match parts.last() {
            Piece::Column(name, _, _) => less.push(name@),
            _ => less,
        }
    }
}

/// The types that the columns are read as, in turn.
pub(in crate::kql) open spec fn column_types(parts: Seq<Piece>) -> Seq<Type>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else {
        let less = column_types(parts.drop_last());
        match parts.last() {
            Piece::Column(_, read, _) => less.push(read),
            _ => less,
        }
    }
}

/// There is a type for each name.
pub(in crate::kql) proof fn lemma_types_named(parts: Seq<Piece>)
    ensures
        column_types(parts).len() == named(parts).len(),
    decreases parts.len(),
{
    if parts.len() > 0 {
        lemma_types_named(parts.drop_last());
    }
}

/// Of a pattern of `string` columns each column is a `string`.
pub(in crate::kql) proof fn lemma_plain_types(parts: Seq<Piece>)
    requires
        all_plain(parts),
    ensures
        column_types(parts).len() == named(parts).len(),
        forall|k: int|
            0 <= k < named(parts).len() ==> #[trigger] column_types(parts)[k] == Type::Str,
    decreases parts.len(),
{
    if parts.len() > 0 {
        let less = parts.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies is_plain(#[trigger] less[i]) by {
            assert(less[i] == parts[i]);
        }
        lemma_plain_types(less);
        assert(is_plain(parts[parts.len() - 1]));
    }
}

// ------------------------------------------------------------------ a split, both ways
/// Whether some texts are a split of `s` from `at` on by these pieces.
spec fn splits(parts: Seq<Piece>, closed: bool, s: Text, at: int, of: Seq<Text>) -> bool {
    &&& of.len() == parts.len()
    &&& covers_all(!closed, of.flatten(), s.skip(at))
    &&& forall|i: int|
        0 <= i < parts.len() ==> match #[trigger] parts[i] {
            Piece::Text(t) => of[i] == t@,
            _ => allowed_there(parts, i, of[i]),
        }
}

/// A bit takes what the meaning allows there.
proof fn lemma_meets(parts: Seq<Piece>, i: int, of: Text)
    requires
        0 <= i < parts.len(),
        !(parts[i] is Text),
    ensures
        meets(bit_at(parts, i), of) == allowed_there(parts, i, of),
{
    assert(has_solid(of) == has_no_space_character(of)) by {
        if has_solid(of) {
            let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] != ' ';
            assert(has_no_space_character(of));
        }
        if has_no_space_character(of) {
            let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] != ' ';
            assert(has_solid(of));
        }
    }
    assert(ends_solid(of) == ends_in_no_space_character(of));
}

/// The texts from a piece on are those from it in the pieces behind the first.
proof fn lemma_texts_skipped(parts: Seq<Piece>, i: int)
    requires
        0 <= i,
        parts.len() > 0,
    ensures
        texts_from(parts.skip(1), i) == texts_from(parts, i + 1),
    decreases parts.len() - i,
{
    let more = parts.skip(1);
    if i < more.len() {
        assert(more[i] == parts[i + 1]);
        lemma_texts_skipped(parts, i + 1);
    }
}

/// The same of a piece and of it further on.
proof fn lemma_must_skipped(parts: Seq<Piece>, i: int)
    requires
        0 <= i < parts.len() - 1,
    ensures
        bit_at(parts.skip(1), i) == bit_at(parts, i + 1),
        forall|of: Text| #[trigger]
            allowed_there(parts.skip(1), i, of) == allowed_there(parts, i + 1, of),
{
    let more = parts.skip(1);
    assert(more[i] == parts[i + 1]);
    lemma_texts_skipped(parts, i + 1);
}

/// What covers a text begins with its start, and the rest covers what is left.
proof fn lemma_covers_more(stops: bool, head: Text, tail: Text, text: Text)
    ensures
        covers_all(stops, head + tail, text) == (head.len() <= text.len() && head == text.take(
            head.len() as int,
        ) && covers_all(stops, tail, text.skip(head.len() as int))),
{
    let all = head + tail;
    let n = head.len() as int;
    if covers_all(stops, all, text) {
        let m = all.len() as int;
        assert(all == text.take(m));
        assert(head =~= all.take(n));
        assert(tail =~= all.skip(n));
        assert(all.take(n) =~= text.take(n));
        assert(all.skip(n) =~= text.skip(n).take(m - n));
        if !stops {
            assert(tail =~= text.skip(n));
        }
    }
    if n <= text.len() && head == text.take(n) && covers_all(stops, tail, text.skip(n)) {
        let m = tail.len() as int;
        assert(tail =~= text.skip(n).take(m));
        assert(all =~= text.take(n + m));
        if !stops {
            assert(all =~= text);
        }
    }
}

proof fn lemma_splits(parts: Seq<Piece>, closed: bool, s: Text, at: nat, of: Seq<Text>)
    requires
        at <= s.len(),
    ensures
        reaches(bits_of(parts), closed, s, at, of) == splits(parts, closed, s, at as int, of),
    decreases parts.len(),
{
    let bits = bits_of(parts);
    if of.len() == parts.len() {
        if parts.len() == 0 {
            assert(of =~= Seq::empty());
            assert(of.flatten() =~= Seq::empty());
            assert(s.skip(at as int).take(0) =~= Seq::empty());
            assert(s.skip(at as int).len() == s.len() - at);
            if at == s.len() {
                assert(s.skip(at as int) =~= Seq::empty());
            }
        } else {
            let more = parts.skip(1);
            let rest = of.skip(1);
            let n = of[0].len();
            assert forall|i: int| 0 <= i < more.len() implies #[trigger] bit_at(more, i) == bit_at(
                parts,
                i + 1,
            ) by {
                lemma_must_skipped(parts, i);
            }
            assert(bits.skip(1) =~= bits_of(more));
            assert(bits[0] == bit_at(parts, 0));
            if !(parts[0] is Text) {
                lemma_meets(parts, 0, of[0]);
            }
            assert(of.drop_first() =~= rest);
            assert(of.flatten() == of[0] + rest.flatten());
            let left = s.skip(at as int);
            lemma_covers_more(!closed, of[0], rest.flatten(), left);
            if at + n <= s.len() {
                lemma_splits(more, closed, s, at + n, rest);
                let to = (at + n) as int;
                assert(left.take(n as int) =~= s.subrange(at as int, to));
                assert(left.skip(n as int) =~= s.skip(to));
                if reaches(bits, closed, s, at, of) {
                    assert forall|i: int| 0 <= i < parts.len() implies match #[trigger] parts[i] {
                        Piece::Text(t) => of[i] == t@,
                        _ => allowed_there(parts, i, of[i]),
                    } by {
                        if i > 0 {
                            assert(more[i - 1] == parts[i]);
                            assert(rest[i - 1] == of[i]);
                            lemma_must_skipped(parts, i - 1);
                        }
                    }
                }
                if splits(parts, closed, s, at as int, of) {
                    assert forall|i: int| 0 <= i < more.len() implies match #[trigger] more[i] {
                        Piece::Text(t) => rest[i] == t@,
                        _ => allowed_there(more, i, rest[i]),
                    } by {
                        assert(more[i] == parts[i + 1]);
                        assert(rest[i] == of[i + 1]);
                        lemma_must_skipped(parts, i);
                    }
                }
            } else {
                assert(of.flatten().len() == n + rest.flatten().len());
                assert(left.len() == s.len() - at);
            }
        }
    }
}

/// The first part that differs says which of two comes first, where each bit up to it is tried
/// from short to long.
proof fn lemma_sooner(bits: Seq<Bit>, a: Seq<Text>, b: Seq<Text>, i: int)
    requires
        0 <= i < a.len(),
        i < b.len(),
        i < bits.len(),
        forall|k: int| 0 <= k <= i ==> !longer_first(#[trigger] bits[k]),
        a[i].len() < b[i].len(),
        forall|k: int| 0 <= k < i ==> (#[trigger] a[k]).len() == b[k].len(),
    ensures
        sooner(bits, a, b),
    decreases i,
{
    assert(!longer_first(bits[0]));
    if i > 0 {
        assert(a[0].len() == b[0].len());
        let (x, y) = (a.skip(1), b.skip(1));
        assert forall|k: int| 0 <= k < i - 1 implies (#[trigger] x[k]).len() == y[k].len() by {
            assert(x[k] == a[k + 1]);
            assert(y[k] == b[k + 1]);
        }
        let rest = bits.skip(1);
        assert forall|k: int| 0 <= k <= i - 1 implies !longer_first(#[trigger] rest[k]) by {
            assert(rest[k] == bits[k + 1]);
        }
        lemma_sooner(rest, x, y, i - 1);
    }
}

// ------------------------------------------------------------------ the match
/// A split as the expression has it: what stands before the match is a part of its own where
/// a text is first.
spec fn joined(parts: Seq<Piece>, pre: Text, of: Seq<Text>) -> Seq<Text> {
    if is_sought(parts) {
        seq![pre] + of
    } else {
        of
    }
}

proof fn lemma_joined(parts: Seq<Piece>, s: Text, pre: Text, of: Seq<Text>)
    requires
        is_sought(parts) || pre.len() == 0,
    ensures
        reaches(all_bits(parts), is_closed(parts), s, 0, joined(parts, pre, of)) == is_split(
            s,
            parts,
            pre,
            of,
        ),
{
    let bits = all_bits(parts);
    let all = joined(parts, pre, of);
    lemma_covers_more(may_stop(parts), pre, of.flatten(), s);
    if is_sought(parts) {
        let n = pre.len();
        assert(bits.skip(1) =~= bits_of(parts));
        assert(all.skip(1) =~= of);
        assert(all[0] == pre);
        if n <= s.len() {
            lemma_splits(parts, is_closed(parts), s, n, of);
            assert(s.subrange(0, n as int) =~= s.take(n as int));
        }
    } else {
        lemma_splits(parts, is_closed(parts), s, 0, of);
        assert(s.skip(0) =~= s);
        assert(pre + of.flatten() =~= of.flatten());
    }
}

/// What comes before another in KQL's words does so as the expression has them.
proof fn lemma_before(parts: Seq<Piece>, p: Text, o: Seq<Text>, pre: Text, of: Seq<Text>)
    requires
        before(p, o, pre, of),
        o.len() == of.len(),
        is_sought(parts) || pre.len() == 0,
        o.len() == parts.len(),
    ensures
        sooner(all_bits(parts), joined(parts, p, o), joined(parts, pre, of)),
{
    let bits = all_bits(parts);
    assert forall|k: int| 0 <= k < bits.len() implies !longer_first(#[trigger] bits[k]) by {}
    let (a, b) = (joined(parts, p, o), joined(parts, pre, of));
    if p.len() < pre.len() {
        lemma_sooner(bits, a, b, 0);
    } else {
        let i = choose|i: int|
            0 <= i < o.len() && i < of.len() && (#[trigger] o[i]).len() < of[i].len() && forall|
                k: int,
            |
                0 <= k < i ==> (#[trigger] o[k]).len() == of[k].len();
        if is_sought(parts) {
            assert forall|k: int| 0 <= k < i + 1 implies (#[trigger] a[k]).len() == b[k].len() by {
                if k > 0 {
                    assert(a[k] == o[k - 1]);
                    assert(b[k] == of[k - 1]);
                }
            }
            assert(a[i + 1] == o[i] && b[i + 1] == of[i]);
            lemma_sooner(bits, a, b, i + 1);
        } else {
            lemma_sooner(bits, a, b, i);
        }
    }
}

/// The split that the expression finds, as KQL's match.
spec fn matched(parts: Seq<Piece>, o: Seq<Text>) -> (Text, Seq<Text>) {
    if is_sought(parts) {
        (o[0], o.skip(1))
    } else {
        (Seq::empty(), o)
    }
}

proof fn lemma_all_read(parts: Seq<Piece>, of: Seq<Text>, relaxed: bool)
    requires
        all_plain(parts),
    ensures
        reads(parts, of, relaxed),
{
    assert forall|i: int| 0 <= i < parts.len() implies match #[trigger] parts[i] {
        Piece::Column(_, ty, _) => ty == Type::Str,
        _ => true,
    } by {
        assert(is_plain(parts[i]));
    }
}

/// No column of such a pattern is of a type that is scanned.
proof fn lemma_plain_fit(parts: Seq<Piece>, s: Text, relaxed: bool, pre: Text, of: Seq<Text>)
    requires
        all_plain(parts),
    ensures
        typed_fit(s, parts, relaxed, pre, of),
{
    assert forall|i: int|
        #![trigger is_scanned(parts, i, relaxed)]
        !is_scanned(parts, i, relaxed) by {
        if 0 <= i < parts.len() {
            assert(is_plain(parts[i]));
        }
    }
    assert forall|i: int| #![trigger is_cut(parts, i, relaxed)] !is_cut(parts, i, relaxed) by {
        if 0 <= i < parts.len() {
            assert(is_plain(parts[i]));
        }
    }
}

/// It is the match, and each column has what the expression holds of it.
proof fn lemma_is_match(parts: Seq<Piece>, s: Text, o: Seq<Text>, relaxed: bool)
    requires
        parts.len() > 0,
        all_plain(parts),
        is_first(all_bits(parts), is_closed(parts), s, 0, o),
    ensures
        ({
            let (pre, of) = matched(parts, o);
            &&& is_match(s, parts, relaxed, pre, of)
            &&& of.len() == parts.len()
            &&& forall|i: int|
                0 <= i < parts.len() && #[trigger] parts[i] is Column ==> of[i] == o[i
                    + if is_sought(parts) {
                    1int
                } else {
                    0
                }]
        }),
{
    let (pre, of) = matched(parts, o);
    assert(joined(parts, pre, of) =~= o);
    lemma_joined(parts, s, pre, of);
    lemma_all_read(parts, of, relaxed);
    lemma_plain_fit(parts, s, relaxed, pre, of);
    // Relaxed, what begins earlier comes before.
    assert forall|p: Text, x: Seq<Text>|
        #![trigger is_split(s, parts, p, x)]
        is_split(s, parts, p, x) implies pre.len() <= p.len() by {
        if p.len() < pre.len() {
            assert(before(p, x, pre, of));
            assert(is_sought(parts) || p.len() == 0);
            lemma_joined(parts, s, p, x);
            lemma_before(parts, p, x, pre, of);
            assert(reaches(all_bits(parts), is_closed(parts), s, 0, joined(parts, p, x)));
        }
    }
    assert(begins_first(s, parts, relaxed, pre));
    assert forall|p: Text, x: Seq<Text>|
        #![trigger is_split(s, parts, p, x)]
        is_split(s, parts, p, x) && typed_fit(s, parts, relaxed, p, x) && reads(
            parts,
            x,
            relaxed,
        ) implies !before(p, x, pre, of) by {
        if before(p, x, pre, of) {
            assert(is_sought(parts) || p.len() == 0);
            lemma_joined(parts, s, p, x);
            lemma_before(parts, p, x, pre, of);
            assert(reaches(all_bits(parts), is_closed(parts), s, 0, joined(parts, p, x)));
        }
    }
}

/// What stands before a match that a column or a `*` begins is that one's.
proof fn lemma_taken_in(parts: Seq<Piece>, s: Text, pre: Text, of: Seq<Text>)
    requires
        parts.len() > 0,
        !is_sought(parts),
        is_split(s, parts, pre, of),
    ensures
        is_split(s, parts, Seq::empty(), seq![pre + of[0]] + of.skip(1)),
{
    let more = seq![pre + of[0]] + of.skip(1);
    assert(more.drop_first() =~= of.skip(1));
    assert(of.drop_first() =~= of.skip(1));
    assert(more.flatten() == more[0] + of.skip(1).flatten());
    assert(of.flatten() == of[0] + of.skip(1).flatten());
    assert(Seq::empty() + more.flatten() =~= pre + of.flatten());
    assert forall|i: int| 0 <= i < parts.len() implies match #[trigger] parts[i] {
        Piece::Text(t) => more[i] == t@,
        _ => allowed_there(parts, i, more[i]),
    } by {
        if i > 0 {
            assert(more[i] == of[i]);
        } else if !(parts[i] is Text) {
            if has_no_space_character(of[0]) {
                let k = choose|k: int| 0 <= k < of[0].len() && #[trigger] of[0][k] != ' ';
                assert(more[0][pre.len() + k] == of[0][k]);
            }
            if ends_in_no_space_character(of[0]) {
                assert(more[0].last() == of[0].last());
            }
        }
    }
}

/// A text with a match is one that the expression finds something in.
proof fn lemma_match_reaches(parts: Seq<Piece>, s: Text, relaxed: bool)
    requires
        parts.len() > 0,
        has_match(s, parts, relaxed),
    ensures
        exists|o: Seq<Text>| #[trigger] reaches(all_bits(parts), is_closed(parts), s, 0, o),
{
    let (pre, of) = choose|p: Text, o: Seq<Text>| #[trigger] is_match(s, parts, relaxed, p, o);
    let (a, b) = if is_sought(parts) {
        (pre, of)
    } else {
        lemma_taken_in(parts, s, pre, of);
        (Seq::empty(), seq![pre + of[0]] + of.skip(1))
    };
    lemma_joined(parts, s, a, b);
    assert(reaches(all_bits(parts), is_closed(parts), s, 0, joined(parts, a, b)));
}

// ------------------------------------------------------------------ the groups
proof fn lemma_held_more(bits: Seq<Bit>, last: Bit)
    ensures
        held(bits.push(last)) == held(bits) + if is_group(last) {
            1nat
        } else {
            0
        },
    decreases bits.len(),
{
    let all = bits.push(last);
    if bits.len() == 0 {
        assert(all.skip(1) =~= Seq::empty());
        assert(held(all.skip(1)) == 0);
    } else {
        assert(all.skip(1) =~= bits.skip(1).push(last));
        lemma_held_more(bits.skip(1), last);
    }
}

/// Only which bits are groups counts.
proof fn lemma_held_same(a: Seq<Bit>, b: Seq<Bit>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> is_group(#[trigger] a[i]) == is_group(b[i]),
    ensures
        held(a) == held(b),
    decreases a.len(),
{
    if a.len() > 0 {
        let (x, y) = (a.skip(1), b.skip(1));
        assert forall|i: int| 0 <= i < x.len() implies is_group(#[trigger] x[i]) == is_group(
            y[i],
        ) by {
            assert(is_group(a[i + 1]) == is_group(b[i + 1]));
        }
        lemma_held_same(x, y);
        assert(is_group(a[0]) == is_group(b[0]));
    }
}

/// There are as many groups as columns.
proof fn lemma_held_named(parts: Seq<Piece>)
    ensures
        held(bits_of(parts)) == named(parts).len(),
        held(all_bits(parts)) == named(parts).len(),
    decreases parts.len(),
{
    let bits = bits_of(parts);
    if parts.len() > 0 {
        let less = parts.drop_last();
        lemma_held_named(less);
        let last = bit_at(parts, parts.len() - 1);
        assert forall|i: int| 0 <= i < bits.len() implies is_group(#[trigger] bits[i]) == is_group(
            bits_of(less).push(last)[i],
        ) by {}
        lemma_held_same(bits, bits_of(less).push(last));
        lemma_held_more(bits_of(less), last);
    }
    assert((seq![Bit::Any] + bits).skip(1) =~= bits);
}

/// The group of a column: how many come before it, and itself.
proof fn lemma_group_number(parts: Seq<Piece>, i: int)
    requires
        0 <= i < parts.len(),
    ensures
        number_of_bit(
            all_bits(parts),
            i + if is_sought(parts) {
                1int
            } else {
                0
            },
        ) == named(parts.take(i)).len() + 1,
{
    let bits = bits_of(parts);
    let less = parts.take(i);
    lemma_held_named(less);
    assert forall|k: int| 0 <= k < i implies is_group(#[trigger] bits.take(i)[k]) == is_group(
        bits_of(less)[k],
    ) by {}
    lemma_held_same(bits.take(i), bits_of(less));
    if is_sought(parts) {
        let all = all_bits(parts).take(i + 1);
        assert(all.skip(1) =~= bits.take(i));
        assert(all[0] is Any);
    }
}

// ------------------------------------------------------------------ the text of it
/// What the code writes of some pieces, and of one more.
pub(in crate::kql) proof fn lemma_one_more_bit(parts: Seq<Piece>, n: int)
    requires
        0 <= n < parts.len(),
    ensures
        body(first_bits(parts, n + 1), false) == body(first_bits(parts, n), false) + (if n == 0
            && parts[0] is Text {
            bit_text(Bit::Any)
        } else {
            Seq::empty()
        }) + bit_text(bit_at(parts, n)),
{
    let last = bit_at(parts, n);
    let (less, more) = (first_bits(parts, n), first_bits(parts, n + 1));
    if n == 0 && is_sought(parts) {
        assert(more =~= Seq::empty().push(Bit::Any).push(last));
        lemma_body_more(Seq::empty(), Bit::Any);
        lemma_body_more(Seq::empty().push(Bit::Any), last);
    } else {
        assert(more =~= less.push(last));
        lemma_body_more(less, last);
    }
    assert(body(more, false) =~= body(less, false) + (if n == 0 && parts[0] is Text {
        bit_text(Bit::Any)
    } else {
        Seq::empty()
    }) + bit_text(last));
}

pub(in crate::kql) proof fn lemma_body_more(bits: Seq<Bit>, last: Bit)
    ensures
        body(bits.push(last), false) == body(bits, false) + bit_text(last),
    decreases bits.len(),
{
    let all = bits.push(last);
    if bits.len() == 0 {
        assert(all.skip(1) =~= Seq::empty());
        assert(body(all.skip(1), false) =~= Seq::empty());
        assert(body(all, false) =~= bit_text(last));
        assert(body(bits, false) + bit_text(last) =~= bit_text(last));
    } else {
        assert(all.skip(1) =~= bits.skip(1).push(last));
        lemma_body_more(bits.skip(1), last);
        assert(body(all, false) =~= body(bits, false) + bit_text(last));
    }
}

/// The `$` stands behind them all.
pub(in crate::kql) proof fn lemma_closed_text(bits: Seq<Bit>)
    ensures
        body(bits, true) == body(bits, false).push('$'),
    decreases bits.len(),
{
    if bits.len() > 0 {
        lemma_closed_text(bits.skip(1));
        assert(body(bits, true) =~= body(bits, false).push('$'));
    } else {
        assert(body(bits, true) =~= body(bits, false).push('$'));
    }
}

pub(in crate::kql) proof fn lemma_escaped_more(t: Text, c: char)
    ensures
        escaped(t.push(c)) == escaped(t) + sign_of(c),
    decreases t.len(),
{
    let all = t.push(c);
    if t.len() == 0 {
        assert(all.skip(1) =~= Seq::empty());
        assert(escaped(all.skip(1)) =~= Seq::empty());
        assert(escaped(all) =~= escaped(t) + sign_of(c));
    } else {
        assert(all.skip(1) =~= t.skip(1).push(c));
        lemma_escaped_more(t.skip(1), c);
        assert(escaped(all) =~= escaped(t) + sign_of(c));
    }
}

/// The columns of some pieces, and of one more.
pub(in crate::kql) proof fn lemma_last_piece(parts: Seq<Piece>, n: int)
    requires
        0 <= n < parts.len(),
    ensures
        named(parts.take(n + 1)) == match parts[n] {
            Piece::Column(name, _, _) => named(parts.take(n)).push(name@),
            _ => named(parts.take(n)),
        },
        column_types(parts.take(n + 1)) == match parts[n] {
            Piece::Column(_, read, _) => column_types(parts.take(n)).push(read),
            _ => column_types(parts.take(n)),
        },
        column_types(parts.take(n)).len() == named(parts.take(n)).len(),
        may_stop(parts.take(n + 1)) == match parts[n] {
            Piece::Skip => true,
            Piece::Text(_) => may_stop(parts.take(n)),
            _ => false,
        },
{
    lemma_types_named(parts.take(n));
    let more = parts.take(n + 1);
    assert(more.drop_last() =~= parts.take(n));
    assert(more.last() == parts[n]);
}

/// The names of the first `n` pieces are the first names.
pub(in crate::kql) proof fn lemma_prefix(parts: Seq<Piece>, n: int)
    requires
        0 <= n <= parts.len(),
    ensures
        named(parts.take(n)).len() <= named(parts).len(),
        column_types(parts).len() == column_types(parts).len(),
        column_types(parts.take(n)).len() == named(parts.take(n)).len(),
        forall|k: int|
            0 <= k < named(parts.take(n)).len() ==> #[trigger] named(parts)[k] == named(
                parts.take(n),
            )[k],
        forall|k: int|
            0 <= k < named(parts.take(n)).len() ==> #[trigger] column_types(parts)[k]
                == column_types(parts.take(n))[k],
    decreases parts.len() - n,
{
    if n == parts.len() {
        assert(parts.take(n) =~= parts);
        if n > 0 {
            lemma_last_piece(parts, n - 1);
        } else {
            assert(parts.len() == 0);
            assert(column_types(parts).len() == named(parts).len());
        }
    } else {
        lemma_prefix(parts, n + 1);
        lemma_last_piece(parts, n);
    }
}

// ------------------------------------------------------------------ what the code is told
/// This outcome alone.
pub(in crate::kql) open spec fn fate(f: Fate<Value>) -> Comes {
    |g: Fate<Value>| g == f
}

/// The same of a test.
pub(in crate::kql) open spec fn truth(t: Fate<Truth>) -> May {
    |g: Fate<Truth>| g == t
}

/// What the first group and those after it take, `""` where nothing matches.
pub(in crate::kql) open spec fn taken(parts: Seq<Piece>, k: int, s: Text) -> Text {
    match regex_matches(
        Dialect::Kusto,
        pattern_of(parts),
        Seq::empty(),
        Case::Exact,
        Asks::First,
        s,
    ) {
        Some(all) => if all.len() == 0 {
            Seq::empty()
        } else {
            group_text(numbered_group(all[0], (k + 1) as nat))
        },
        None => Seq::empty(),
    }
}

/// The same of what a value comes to.
pub(in crate::kql) open spec fn taken_of(parts: Seq<Piece>, k: int, f: Fate<Value>) -> Fate<Value> {
    match f {
        Ok(v) => Ok(Value::Str(taken(parts, k, meant(v)))),
        Err(stop) => Err(stop),
    }
}

/// Whether a text that a value comes to has a match.
pub(in crate::kql) open spec fn fitting(parts: Seq<Piece>, relaxed: bool, f: Fate<Value>) -> Fate<
    Truth,
> {
    match f {
        Ok(v) => Ok(
            if has_match(meant(v), parts, relaxed) {
                Truth::True
            } else {
                Truth::False
            },
        ),
        Err(stop) => Err(stop),
    }
}

/// Whether a predicate says of a text whether it has a match, where something is claimed
/// of the pattern and the text.
pub(in crate::kql) open spec fn tests_fit(parts: Seq<Piece>, text: Term, r: Predicate) -> bool {
    forall|relaxed: bool, w: World, at: Scope, f: Fate<Value>| #[trigger]
        worth_any(w, text, at, fate(f)) && (f matches Ok(v) ==> v is Str && is_sure(
            parts,
            meant(v),
        )) && all_covered(parts, relaxed) ==> may_be(
            w,
            r,
            at,
            truth(#[trigger] fitting(parts, relaxed, f)),
        )
}

/// Whether a term gives what a column takes of a text.
pub(in crate::kql) open spec fn takes_group(
    parts: Seq<Piece>,
    k: int,
    text: Term,
    r: Term,
) -> bool {
    forall|w: World, at: Scope, f: Fate<Value>| #[trigger]
        worth_any(w, text, at, fate(f)) && (f matches Ok(v) ==> v is Str) ==> worth_any(
            w,
            r,
            at,
            fate(taken_of(parts, k, f)),
        )
}

/// There are not more names than pieces.
pub(in crate::kql) proof fn lemma_few_names(parts: Seq<Piece>)
    ensures
        named(parts).len() <= parts.len(),
    decreases parts.len(),
{
    if parts.len() > 0 {
        lemma_few_names(parts.drop_last());
        lemma_few_names(parts.drop_first());
    }
}

/// The same of a text that is written the same.
pub(in crate::kql) proof fn lemma_again(x: Term, text: Term)
    requires
        x.formal() == text.formal(),
    ensures
        forall|parts: Seq<Piece>, r: Predicate|
            tests_fit(parts, x, r) ==> #[trigger] tests_fit(parts, text, r),
        forall|parts: Seq<Piece>, k: int, r: Term|
            takes_group(parts, k, x, r) ==> #[trigger] takes_group(parts, k, text, r),
{
    assert forall|w: World, at: Scope, may: Comes| #[trigger]
        worth_any(w, text, at, may) implies worth_any(w, x, at, may) by {}
    assert forall|parts: Seq<Piece>, r: Predicate|
        tests_fit(parts, x, r) implies #[trigger] tests_fit(parts, text, r) by {
        assert forall|relaxed: bool, w: World, at: Scope, f: Fate<Value>| #[trigger]
            worth_any(w, text, at, fate(f)) && (f matches Ok(v) ==> v is Str && is_sure(
                parts,
                meant(v),
            )) && all_covered(parts, relaxed) implies may_be(
            w,
            r,
            at,
            truth(#[trigger] fitting(parts, relaxed, f)),
        ) by {
            assert(worth_any(w, x, at, fate(f)));
        }
    }
    assert forall|parts: Seq<Piece>, k: int, r: Term|
        takes_group(parts, k, x, r) implies #[trigger] takes_group(parts, k, text, r) by {
        assert forall|w: World, at: Scope, f: Fate<Value>| #[trigger]
            worth_any(w, text, at, fate(f)) && (f matches Ok(v) ==> v is Str) implies worth_any(
            w,
            r,
            at,
            fate(taken_of(parts, k, f)),
        ) by {
            assert(worth_any(w, x, at, fate(f)));
        }
    }
}

/// The test that the code makes of a text says whether it has a match.
pub(in crate::kql) proof fn lemma_test_fits(
    w: World,
    r: Predicate,
    x: Term,
    op: Op,
    values: Seq<Term>,
    at: Scope,
    f: Fate<Value>,
    parts: Seq<Piece>,
    relaxed: bool,
)
    requires
        parts.len() > 0,
        all_covered(parts, relaxed),
        op matches Op::Regex(case, dialect, flags, span) && case.formal() == Case::Exact.formal()
            && dialect is Kusto && flags@.len() == 0 && span is Part,
        compares(r.formal(), x.formal(), op, each(values), Truth::False.formal()),
        values.len() == 1,
        forall|y: means::Term| #[trigger]
            says_term(values[0].formal(), y) ==> y == means::Term::Const(
                Value::Str(pattern_of(parts)),
            ),
        f matches Ok(v) ==> v is Str && is_sure(parts, meant(v)),
        worth_any(w, x, at, fate(f)),
    ensures
        may_be(w, r, at, truth(fitting(parts, relaxed, f))),
{
    let is = fate(f);
    let out = truth(fitting(parts, relaxed, f));
    let pattern = Value::Str(pattern_of(parts));
    let b = seq![just(pattern)];
    let flags = match op {
        Op::Regex(_, _, flags, _) => flags@,
        _ => arbitrary(),
    };
    assert(flags =~= Seq::empty());
    let how = means::Op::Regex(
        means::Choice::Set(Dialect::Kusto),
        Seq::empty(),
        means::Choice::Set(Span::Part),
    );
    Dialect::Kusto.lemma_reads();
    Span::Part.lemma_reads();
    Case::Exact.lemma_reads();
    assert(op_says(op, how) && case_says(op, means::Choice::Set(Case::Exact)));
    lemma_text_worth(w, values[0], at, pattern_of(parts));
    let p = usual_test(how, Case::Exact, Truth::False);
    lemma_usual_test_may_be(w, r, x, op, values, Truth::False, how, Case::Exact, at, is, b);
    let may = tried(w.env, w.module.tokenizers, p, is, b);
    assert forall|t: Fate<Truth>| #[trigger] may(t) implies out(t) by {
        let (g, fates) = choose|g: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger is(g), drawn(b, fates)]
            is(g) && drawn(b, fates) && t == compared(
                w.env,
                w.module.tokenizers,
                p,
                g,
                in_order(fates),
            );
        assert(b[0](fates[0]));
        lemma_single(fates);
        assert(in_order(fates) == Ok::<Seq<Value>, Stop>(seq![pattern]));
        if let Ok(v) = f {
            lemma_found(w, p, how, v, parts, relaxed);
        }
    }
    lemma_wider_may_be(w, r, at, may, out);
}

/// Whether a predicate is true of a text in which the bits find something, sure or not.
pub(in crate::kql) open spec fn reach_fits(parts: Seq<Piece>, text: Term, r: Predicate) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth_any(w, text, at, fate(Ok(v))) && v is Str && (exists|o: Seq<Text>| #[trigger]
            reaches(scan_bits(parts), is_closed(parts), meant(v), 0, o)) ==> may_be(
            w,
            r,
            at,
            truth(Ok(Truth::True)),
        )
}

/// The test that the code makes is such a one.
pub(in crate::kql) proof fn lemma_test_reaches(
    w: World,
    r: Predicate,
    x: Term,
    op: Op,
    values: Seq<Term>,
    at: Scope,
    v: Value,
    parts: Seq<Piece>,
)
    requires
        op matches Op::Regex(case, dialect, flags, span) && case.formal() == Case::Exact.formal()
            && dialect is Kusto && flags@.len() == 0 && span is Part,
        compares(r.formal(), x.formal(), op, each(values), Truth::False.formal()),
        values.len() == 1,
        forall|y: means::Term| #[trigger]
            says_term(values[0].formal(), y) ==> y == means::Term::Const(
                Value::Str(pattern_of(parts)),
            ),
        v is Str,
        exists|o: Seq<Text>| #[trigger] reaches(scan_bits(parts), is_closed(parts), meant(v), 0, o),
        worth_any(w, x, at, fate(Ok(v))),
    ensures
        may_be(w, r, at, truth(Ok(Truth::True))),
{
    let is = fate(Ok(v));
    let out = truth(Ok(Truth::True));
    let pattern = Value::Str(pattern_of(parts));
    let b = seq![just(pattern)];
    let flags = match op {
        Op::Regex(_, _, flags, _) => flags@,
        _ => arbitrary(),
    };
    assert(flags =~= Seq::empty());
    let how = means::Op::Regex(
        means::Choice::Set(Dialect::Kusto),
        Seq::empty(),
        means::Choice::Set(Span::Part),
    );
    Dialect::Kusto.lemma_reads();
    Span::Part.lemma_reads();
    Case::Exact.lemma_reads();
    assert(op_says(op, how) && case_says(op, means::Choice::Set(Case::Exact)));
    lemma_text_worth(w, values[0], at, pattern_of(parts));
    let p = usual_test(how, Case::Exact, Truth::False);
    lemma_usual_test_may_be(w, r, x, op, values, Truth::False, how, Case::Exact, at, is, b);
    let may = tried(w.env, w.module.tokenizers, p, is, b);
    assert forall|t: Fate<Truth>| #[trigger] may(t) implies out(t) by {
        let (g, fates) = choose|g: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger is(g), drawn(b, fates)]
            is(g) && drawn(b, fates) && t == compared(
                w.env,
                w.module.tokenizers,
                p,
                g,
                in_order(fates),
            );
        assert(b[0](fates[0]));
        lemma_single(fates);
        assert(in_order(fates) == Ok::<Seq<Value>, Stop>(seq![pattern]));
        lemma_one_text(w, p, how, v->Str_0, pattern_of(parts));
        lemma_matched(scan_bits(parts), is_closed(parts), Asks::Part, v->Str_0);
    }
    lemma_wider_may_be(w, r, at, may, out);
}

/// What an expression says of one text: nothing where Kusto does not take it.
pub(in crate::kql) open spec fn said_of(pattern: Text, s: Text) -> Truth {
    match regex_matches(Dialect::Kusto, pattern, Seq::empty(), Case::Exact, Asks::Part, s) {
        Some(all) => if all.len() > 0 {
            Truth::True
        } else {
            Truth::False
        },
        None => Truth::Unknown,
    }
}

proof fn lemma_one_compared(w: World, p: means::Test, how: means::Op, s: Text, pattern: Text)
    requires
        p == usual_test(how, Case::Exact, Truth::False),
        how == means::Op::Regex(
            means::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
    ensures
        compare(w.env, w.module.tokenizers, p, Value::Str(s), Value::Str(pattern)) == said_of(
            pattern,
            s,
        ),
{
    let (e, own) = (w.env, w.module.tokenizers);
    assert(conversion(p.op, taken_if(e, p.convert)) is None);
    assert(compare(e, own, p, Value::Str(s), Value::Str(pattern)) == on_texts(
        e,
        own,
        how,
        Case::Exact,
        s,
        pattern,
    ));
    lemma_on_texts(e, own, how, s, pattern);
}

proof fn lemma_on_texts(e: Env, own: Map<Text, Text>, how: means::Op, s: Text, pattern: Text)
    requires
        how == means::Op::Regex(
            means::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
    ensures
        on_texts(e, own, how, Case::Exact, s, pattern) == said_of(pattern, s),
{
    reveal(on_texts);
    assert(env::taken(e, means::Choice::Set(Dialect::Kusto)) == Dialect::Kusto);
    assert(env::taken(e, means::Choice::Set(Span::Part)) == Span::Part);
}

/// One text, tested by one expression.
pub(in crate::kql) proof fn lemma_one_text(
    w: World,
    p: means::Test,
    how: means::Op,
    s: Text,
    pattern: Text,
)
    requires
        p == usual_test(how, Case::Exact, Truth::False),
        how == means::Op::Regex(
            means::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
    ensures
        test(w.env, w.module.tokenizers, p, Value::Str(s), seq![Value::Str(pattern)]) == (
        if said_of(pattern, s) is True {
            Truth::True
        } else {
            Truth::False
        }),
{
    hide(said_of);
    hide(compare);
    let (e, own) = (w.env, w.module.tokenizers);
    let (v, x) = (Value::Str(s), Value::Str(pattern));
    lemma_one_compared(w, p, how, s, pattern);
    let values = seq![x];
    lemma_compared_plain(values, Elements::Any);
    let each = values.map_values(|x: Value| compare(e, own, p, v, x));
    assert(each =~= seq![compare(e, own, p, v, x)]);
    assert(each[0] == compare(e, own, p, v, x));
    assert(each.contains(each[0]));
    reveal(test);
}

/// One text, tested by the expression.
proof fn lemma_found(
    w: World,
    p: means::Test,
    how: means::Op,
    v: Value,
    parts: Seq<Piece>,
    relaxed: bool,
)
    requires
        parts.len() > 0,
        all_covered(parts, relaxed),
        v is Str,
        is_sure(parts, meant(v)),
        p == usual_test(how, Case::Exact, Truth::False),
        how == means::Op::Regex(
            means::Choice::Set(Dialect::Kusto),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
    ensures
        test(w.env, w.module.tokenizers, p, v, seq![Value::Str(pattern_of(parts))]) == if has_match(
            meant(v),
            parts,
            relaxed,
        ) {
            Truth::True
        } else {
            Truth::False
        },
{
    lemma_one_text(w, p, how, v->Str_0, pattern_of(parts));
    lemma_sure_tests(parts, v->Str_0, relaxed, Asks::Part);
}

/// The group that the code reads of a text is what the column takes.
pub(in crate::kql) proof fn lemma_group_taken(
    w: World,
    r: Term,
    at: Scope,
    f: Fate<Value>,
    parts: Seq<Piece>,
    n: nat,
)
    requires
        parts.len() > 0,
        n > 0,
        f matches Ok(v) ==> v is Str,
        worth_any(w, r, at, first_group(fate(f), pattern_of(parts), Case::Exact, n)),
    ensures
        worth_any(w, r, at, fate(taken_of(parts, n - 1, f))),
{
    let is = fate(f);
    let more = fate(taken_of(parts, n - 1, f));
    let may = first_group(is, pattern_of(parts), Case::Exact, n);
    assert forall|g: Fate<Value>| #[trigger] may(g) implies more(g) by {
        if let Ok(v) = f {
            lemma_captured(scan_bits(parts), is_closed(parts), meant(v));
        }
    }
    lemma_wider_worth_any(w, r, at, may, more);
}

/// A test of a text by the expression says whether it has a match.
pub(in crate::kql) proof fn lemma_tests(parts: Seq<Piece>, s: Text, relaxed: bool, asks: Asks)
    requires
        parts.len() > 0,
        all_plain(parts),
        asks is Part || asks is First,
    ensures
        regex_matches(
            Dialect::Kusto,
            pattern_of(parts),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && (all.len() > 0) == has_match(s, parts, relaxed),
{
    lemma_plain_bits(parts);
    let (bits, closed) = (all_bits(parts), is_closed(parts));
    lemma_matched(bits, closed, asks, s);
    lemma_captured(bits, closed, s);
    lemma_matched(bits, closed, Asks::First, s);
    if has_match(s, parts, relaxed) {
        lemma_match_reaches(parts, s, relaxed);
    }
    if exists|o: Seq<Text>| #[trigger] reaches(bits, closed, s, 0, o) {
        let o = choose|o: Seq<Text>| #[trigger] is_first(bits, closed, s, 0, o);
        lemma_is_match(parts, s, o, relaxed);
    }
}

/// Whether the groups of a match have what each column takes.
pub(in crate::kql) open spec fn holds_columns(
    parts: Seq<Piece>,
    groups: Seq<Option<Text>>,
    of: Seq<Text>,
) -> bool {
    &&& of.len() == parts.len()
    &&& groups.len() == named(parts).len() + 1
    &&& forall|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column ==> named(parts.take(i)).len() + 1
            < groups.len() && groups[named(parts.take(i)).len() as int + 1] == Some(of[i])
}

/// The first match that the expression finds is KQL's, and its groups are the columns.
pub(in crate::kql) proof fn lemma_captures(parts: Seq<Piece>, s: Text, relaxed: bool)
    requires
        parts.len() > 0,
        all_plain(parts),
        has_match(s, parts, relaxed),
    ensures
        regex_matches(
            Dialect::Kusto,
            pattern_of(parts),
            Seq::empty(),
            Case::Exact,
            Asks::First,
            s,
        ) matches Some(all) && all.len() > 0 && exists|pre: Text, of: Seq<Text>| #[trigger]
            is_match(s, parts, relaxed, pre, of) && holds_columns(parts, all[0].groups, of),
{
    hide(is_match);
    lemma_plain_bits(parts);
    let (bits, closed) = (all_bits(parts), is_closed(parts));
    lemma_tests(parts, s, relaxed, Asks::First);
    lemma_captured(bits, closed, s);
    let all = regex_matches(
        Dialect::Kusto,
        pattern_of(parts),
        Seq::empty(),
        Case::Exact,
        Asks::First,
        s,
    )->0;
    let groups = all[0].groups;
    let o = choose|o: Seq<Text>| #[trigger]
        is_first(bits, closed, s, 0, o) && holds_parts(bits, groups, o);
    lemma_is_match(parts, s, o, relaxed);
    lemma_held_named(parts);
    let (pre, of) = matched(parts, o);
    let more = if is_sought(parts) {
        1int
    } else {
        0
    };
    assert forall|i: int| 0 <= i < parts.len() && #[trigger] parts[i] is Column implies named(
        parts.take(i),
    ).len() + 1 < groups.len() && groups[named(parts.take(i)).len() as int + 1] == Some(of[i]) by {
        lemma_group_number(parts, i);
        assert(bits[i + more] == bit_at(parts, i));
        assert(bits[i + more] is Held);
    }
    assert(is_match(s, parts, relaxed, pre, of) && holds_columns(parts, groups, of));
}

} // verus!
