//! What is claimed of a `parse` with typed columns, and of which texts (#5243): where the
//! bits find nothing there is no match, and where their first split has plain tokens it is
//! the match and a column's group is its text, of a typed column its token.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each};
use opentide_semantics::lazy::{
    Bit, held, holds_parts, is_first, is_group, lemma_captured, lemma_matched, number_of_bit,
    reaches, sooner,
};
use opentide_semantics::text::{Asks, regex_matches};
use opentide_semantics::value::{Record, Text, Value, over, with};
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

use super::captured::{all_apart, has_mark, lemma_first_names, tells_column};
use super::meaning::tables::parsed::{
    as_declared, column_stops, has_match, is_cut, is_match, parses_text, scanned_type, scans,
    sets_piece, sets_read, takes, texts_from, trimmed_back, trimmed_front, with_pieces,
};
use super::meaning::tables::rows::set_value;
use super::meaning::texts::text_of as meant;
use super::meaning::values::{as_written, asks, converted};
use super::meaning::{Asked, Tabled};
use super::patterned::{
    all_plain, bits_from, covered_type, fate, has_blank, has_gap, is_closed, is_plain, is_sought,
    kind_of, lemma_last_piece, lemma_tests, named, pattern_of, piece_bits, scan_bits, taken,
    taken_of,
};
use super::scanned::{
    all_scannable, apart, behind, is_typed, lemma_none, lemma_off, lemma_one,
    lemma_plain_token_scans, none_open, off, pieces, plain, pre_of, token_blind, token_of,
    type_of_piece,
};
use super::tree::Parse;
use super::tree::Piece;
use super::types::Type;
use crate::esql::value::doubled;
use crate::form::Predicate;
use crate::form::{Term, Value as _};
use crate::made::says_term;
use crate::profile::RowsSay;
use crate::told::exact::may_be;
use crate::told::outcomes::drafts::lemma_wider_worth_any;
use crate::told::outcomes::worth_any;
use crate::told::outcomes::{Comes, told_truth};
use crate::told::outcomes::{in_order, just};
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::unicode::unicode_space;

verus! {

// ------------------------------------------------------------------ what is covered, where sure
/// Whether something is claimed of a pattern: one of `string` columns always; one with
/// typed columns not relaxed, apart, none open, read as the types that are declared.
pub(in crate::kql) open spec fn all_covered(parts: Seq<Piece>, relaxed: bool) -> bool {
    all_plain(parts) || {
        &&& !relaxed
        &&& all_scannable(parts)
        &&& apart(parts)
        &&& none_open(parts)
        &&& token_blind()
        &&& forall|i: int|
            0 <= i < parts.len() ==> (#[trigger] parts[i] matches Piece::Column(_, read, declared)
                ==> read == declared)
    }
}

/// Whether what stands behind the piece at `i` starts with a character that is neither ASCII
/// nor white space. A letter or a digit of another script is one the code does not try a
/// capture's shape before, which [`is_open`] does not say: nothing is claimed there.
pub(in crate::kql) open spec fn is_lettered(parts: Seq<Piece>, i: int) -> bool {
    let b = behind(parts, i);
    b.len() > 0 && (b[0] as u32) >= 128 && !unicode_space(b[0])
}

pub(in crate::kql) open spec fn none_lettered(parts: Seq<Piece>) -> bool {
    forall|i: int| #[trigger] is_typed(parts, i) ==> !is_lettered(parts, i)
}

/// The typed patterns that the code writes a pattern of its own for and is proved to.
pub(in crate::kql) open spec fn takes_typed(parts: Seq<Piece>, relaxed: bool) -> bool {
    &&& !all_plain(parts)
    &&& !relaxed
    &&& all_scannable(parts)
    &&& apart(parts)
    &&& none_open(parts)
    &&& none_lettered(parts)
    &&& forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i] matches Piece::Column(_, read, declared)
            ==> read == declared)
}

/// Whether the tokens of a split are plain, a `real`'s and a `guid`'s of a value that is
/// there.
pub(in crate::kql) open spec fn plain_tokens(parts: Seq<Piece>, o: Seq<Text>) -> bool {
    forall|i: int| #[trigger]
        is_typed(parts, i) ==> (parts[i] matches Piece::Column(_, ty, _) && plain(
            ty,
            token_of(parts, o, i),
        ) && (ty == Type::Real || ty == Type::Guid ==> scans(ty, token_of(parts, o, i))))
}

/// Whether a text is one of which something is claimed: the bits find nothing in it, or
/// what they find first has plain tokens.
pub(in crate::kql) open spec fn is_sure(parts: Seq<Piece>, s: Text) -> bool {
    forall|o: Seq<Text>| #[trigger]
        is_first(scan_bits(parts), is_closed(parts), s, 0, o) ==> plain_tokens(parts, o)
}

/// Every text is, of `string` columns.
pub(in crate::kql) proof fn lemma_plain_sure(parts: Seq<Piece>, s: Text)
    requires
        all_plain(parts),
    ensures
        is_sure(parts, s),
{
    assert forall|i: int| !#[trigger] is_typed(parts, i) by {
        if 0 <= i < parts.len() {
            assert(is_plain(parts[i]));
        }
    }
}

/// A test of a text by the expression says whether it has a match, where sure.
pub(in crate::kql) proof fn lemma_sure_tests(parts: Seq<Piece>, s: Text, relaxed: bool, asks: Asks)
    requires
        parts.len() > 0,
        all_covered(parts, relaxed),
        is_sure(parts, s),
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
    if all_plain(parts) {
        lemma_tests(parts, s, relaxed, asks);
    } else {
        let (bits, closed) = (scan_bits(parts), is_closed(parts));
        lemma_matched(bits, closed, asks, s);
        lemma_captured(bits, closed, s);
        lemma_matched(bits, closed, Asks::First, s);
        if exists|o: Seq<Text>| #[trigger] reaches(bits, closed, s, 0, o) {
            let o = choose|o: Seq<Text>| #[trigger] is_first(bits, closed, s, 0, o);
            assert(plain_tokens(parts, o));
            lemma_one(parts, s, o);
            assert(is_match(s, parts, false, pre_of(parts, o), pieces(parts, o)));
        } else {
            lemma_none(parts, s);
        }
    }
}

// ------------------------------------------------------------------ the groups
proof fn lemma_held_add(a: Seq<Bit>, b: Seq<Bit>)
    ensures
        held(a + b) == held(a) + held(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert((a + b)[0] == a[0]);
        lemma_held_add(a.skip(1), b);
    }
}

/// Which of a column's bits is its group.
pub(in crate::kql) open spec fn group_bit(parts: Seq<Piece>, i: int) -> int {
    off(parts, i) + if is_typed(parts, i) && has_blank(parts, i) {
        1int
    } else {
        0
    }
}

/// A column has one group, and no other piece has one.
proof fn lemma_held_piece(parts: Seq<Piece>, i: int)
    requires
        0 <= i < parts.len(),
    ensures
        held(piece_bits(parts, i)) == if parts[i] is Column {
            1nat
        } else {
            0nat
        },
        parts[i] is Column ==> ({
            let b = group_bit(parts, i) - off(parts, i);
            &&& 0 <= b < piece_bits(parts, i).len()
            &&& is_group(piece_bits(parts, i)[b])
            &&& held(piece_bits(parts, i).skip(b)) == 1
        }),
{
    reveal_with_fuel(held, 4);
    let bits = piece_bits(parts, i);
    if let Piece::Column(_, ty, _) = parts[i] {
        if covered_type(ty) {
            let token = seq![Bit::Token(kind_of(ty))];
            let gap = if has_gap(parts, i) {
                seq![Bit::Gap(texts_from(parts, i + 1) == seq![' '])]
            } else {
                Seq::empty()
            };
            let blank = if has_blank(parts, i) {
                seq![Bit::Blank]
            } else {
                Seq::empty()
            };
            assert(bits == blank + token + gap);
            assert(held(token) == 1) by {
                assert(token.skip(1) =~= Seq::empty());
            }
            assert(held(gap) == 0) by {
                if gap.len() > 0 {
                    assert(gap.skip(1) =~= Seq::empty());
                }
            }
            assert(held(blank) == 0) by {
                if blank.len() > 0 {
                    assert(blank.skip(1) =~= Seq::empty());
                }
            }
            lemma_held_add(blank, token);
            lemma_held_add(blank + token, gap);
            lemma_held_add(token, gap);
            let b = group_bit(parts, i) - off(parts, i);
            assert(b == blank.len());
            assert(bits.skip(b) =~= token + gap);
            assert(bits[b] == token[0]);
        } else {
            assert(bits.skip(1) =~= Seq::empty());
            assert(bits.skip(0) =~= bits);
        }
    } else {
        assert(bits.skip(1) =~= Seq::empty());
    }
}

/// The groups from a piece on are for the columns from it on.
proof fn lemma_held_from(parts: Seq<Piece>, i: int)
    requires
        0 <= i <= parts.len(),
    ensures
        held(bits_from(parts, i)) + named(parts.take(i)).len() == named(parts).len(),
    decreases parts.len() - i,
{
    if i < parts.len() {
        lemma_held_from(parts, i + 1);
        lemma_held_piece(parts, i);
        lemma_held_add(piece_bits(parts, i), bits_from(parts, i + 1));
        lemma_last_piece(parts, i);
    } else {
        assert(parts.take(i) =~= parts);
    }
}

/// There are as many groups as columns, and a column's is numbered after those before it.
proof fn lemma_column_group(parts: Seq<Piece>, i: int)
    requires
        0 <= i < parts.len(),
        parts[i] is Column,
    ensures
        0 <= group_bit(parts, i) < scan_bits(parts).len(),
        is_group(scan_bits(parts)[group_bit(parts, i)]),
        number_of_bit(scan_bits(parts), group_bit(parts, i)) == named(parts.take(i)).len() + 1,
        held(scan_bits(parts)) == named(parts).len(),
{
    let bits = scan_bits(parts);
    let at = group_bit(parts, i);
    let b = at - off(parts, i);
    let own = piece_bits(parts, i);
    let after = bits_from(parts, i + 1);
    lemma_held_piece(parts, i);
    lemma_off(parts, i);
    assert(bits_from(parts, i) == own + after);
    assert(bits.skip(at) =~= own.skip(b) + after) by {
        assert(bits.skip(at) =~= bits.skip(off(parts, i)).skip(b));
    }
    assert(bits[at] == own[b]) by {
        assert(bits.skip(off(parts, i))[b] == bits[at]);
    }
    lemma_held_add(own.skip(b), after);
    lemma_held_from(parts, i + 1);
    lemma_last_piece(parts, i);
    assert(bits =~= bits.take(at) + bits.skip(at));
    lemma_held_add(bits.take(at), bits.skip(at));
    // All of them.
    lemma_held_from(parts, 0);
    assert(parts.take(0) =~= Seq::empty());
    if is_sought(parts) {
        assert(bits.skip(1) =~= bits_from(parts, 0));
    }
}

/// Where sure, the first match that the expression finds is KQL's, and the group of a
/// column is its text, of a typed column its token.
pub(in crate::kql) proof fn lemma_typed_captures(parts: Seq<Piece>, s: Text)
    requires
        parts.len() > 0,
        all_covered(parts, false),
        !all_plain(parts),
        is_sure(parts, s),
        has_match(s, parts, false),
    ensures
        regex_matches(
            Dialect::Kusto,
            pattern_of(parts),
            Seq::empty(),
            Case::Exact,
            Asks::First,
            s,
        ) matches Some(all) && all.len() > 0 && exists|o: Seq<Text>| #[trigger]
            is_first(scan_bits(parts), is_closed(parts), s, 0, o) && is_match(
                s,
                parts,
                false,
                pre_of(parts, o),
                pieces(parts, o),
            ) && forall|i: int|
                0 <= i < parts.len() && #[trigger] parts[i] is Column ==> named(parts.take(i)).len()
                    + 1 < all[0].groups.len() && all[0].groups[named(parts.take(i)).len() as int
                    + 1] == Some(
                    if is_typed(parts, i) {
                        trimmed_back(trimmed_front(pieces(parts, o)[i]))
                    } else {
                        pieces(parts, o)[i]
                    },
                ),
{
    hide(is_match);
    let (bits, closed) = (scan_bits(parts), is_closed(parts));
    lemma_sure_tests(parts, s, false, Asks::First);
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
    assert(plain_tokens(parts, o));
    lemma_one(parts, s, o);
    assert forall|i: int| 0 <= i < parts.len() && #[trigger] parts[i] is Column implies named(
        parts.take(i),
    ).len() + 1 < groups.len() && groups[named(parts.take(i)).len() as int + 1] == Some(
        if is_typed(parts, i) {
            trimmed_back(trimmed_front(pieces(parts, o)[i]))
        } else {
            pieces(parts, o)[i]
        },
    ) by {
        lemma_column_group(parts, i);
        let at = group_bit(parts, i);
        assert(is_group(bits[at]));
        assert(groups[number_of_bit(bits, at) as int] == Some(o[at]));
        if !is_typed(parts, i) {
            lemma_off(parts, i + 1);
            lemma_off(parts, i);
            assert(piece_bits(parts, i).len() == 1);
            let one = o.subrange(at, at + 1);
            assert(off(parts, i + 1) == at + 1);
            assert(o.len() == bits.len());
            assert(one.drop_first() =~= Seq::empty());
            assert(one.drop_first().flatten() =~= Seq::empty());
            assert(one.flatten() =~= o[at]);
        }
    }
}

// ------------------------------------------------------------------ a value for each column
/// What the column at `i` may be given of a text. A `string` column: what the expression
/// takes. A typed one: what a conversion of it may be, and null with no match.
pub(in crate::kql) open spec fn given(q: Asked, parts: Seq<Piece>, s: Text, i: int) -> spec_fn(
    Fate<Value>,
) -> bool {
    match parts[i] {
        Piece::Column(_, ty, _) => {
            let tok = Value::Str(taken(parts, named(parts.take(i)).len() as int, s));
            if ty == Type::Str {
                just(tok)
            } else if has_match(s, parts, false) {
                as_written(converted(q, just(tok), Type::Str, ty), Type::Str, ty, Some(tok))
            } else {
                just(Value::Missing)
            }
        },
        _ => just(Value::Missing),
    }
}

/// Whether `picked` has for each column, in turn, a value that it may be given.
pub(in crate::kql) open spec fn all_given(
    q: Asked,
    parts: Seq<Piece>,
    s: Text,
    picked: Seq<Value>,
) -> bool {
    &&& picked.len() == named(parts).len()
    &&& forall|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column ==> given(q, parts, s, i)(
            Ok(picked[named(parts.take(i)).len() as int]),
        )
}

/// A row with the columns of the first `n` pieces, each the value picked for it.
pub(in crate::kql) open spec fn picked_row(
    parts: Seq<Piece>,
    row: Record,
    picked: Seq<Value>,
    n: nat,
) -> Record
    decreases n,
{
    if 0 < n <= parts.len() {
        let before = picked_row(parts, row, picked, (n - 1) as nat);
        match parts[n - 1] {
            Piece::Column(name, _, _) => with(
                before,
                name@,
                picked[named(parts.take(n - 1)).len() as int],
            ),
            _ => before,
        }
    } else {
        row
    }
}

/// The values of `string` columns: the texts.
pub(in crate::kql) open spec fn texts_picked(parts: Seq<Piece>, s: Text) -> Seq<Value> {
    Seq::new(named(parts).len(), |k: int| Value::Str(taken(parts, k, s)))
}

/// A column's place among the names.
pub(in crate::kql) proof fn lemma_name_there(parts: Seq<Piece>, i: int)
    requires
        0 <= i < parts.len(),
        parts[i] is Column,
    ensures
        named(parts.take(i)).len() < named(parts).len(),
{
    lemma_last_piece(parts, i);
    lemma_column_group(parts, i);
    lemma_held_from(parts, i + 1);
}

/// The row of such values is one that KQL says of the match that `of` is, or of none.
proof fn lemma_picked_pieces(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    s: Text,
    row: Record,
    picked: Seq<Value>,
    of: Option<Seq<Text>>,
    n: nat,
)
    requires
        n <= parts.len(),
        all_covered(parts, false),
        !all_plain(parts),
        all_apart(named(parts)),
        t.stored == Map::<Text, Text>::empty(),
        all_given(q, parts, s, picked),
        of is None ==> !has_match(s, parts, false) && forall|k: int| #[trigger]
            taken(parts, k, s) == Seq::<char>::empty(),
        of matches Some(of) ==> has_match(s, parts, false) && forall|i: int|
            0 <= i < parts.len() && #[trigger] parts[i] is Column ==> taken(
                parts,
                named(parts.take(i)).len() as int,
                s,
            ) == if is_typed(parts, i) {
                trimmed_back(trimmed_front(of[i]))
            } else {
                of[i]
            },
    ensures
        with_pieces(q, t, parts, false, row, of, n, picked_row(parts, row, picked, n)),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as int;
        lemma_picked_pieces(q, t, parts, s, row, picked, of, m as nat);
        let before = picked_row(parts, row, picked, m as nat);
        let out = picked_row(parts, row, picked, n);
        if let Piece::Column(name, read, declared) = parts[m] {
            let k = named(parts.take(m)).len() as int;
            let got = picked[k];
            lemma_last_piece(parts, m);
            lemma_first_names(parts, n as int);
            assert(named(parts)[k] == name@) by {
                assert(named(parts.take(n as int))[k] == name@);
            }
            assert(doubled(name@) == name@);
            assert(read == declared);
            assert(given(q, parts, s, m)(Ok(got)));
            assert(read == Type::Str || covered_type(read));
            assert(read != Type::Str ==> is_typed(parts, m) && !is_cut(parts, m, false)
                && scanned_type(read));
            assert(takes(q, parts, false, of, n, got));
            assert(as_declared(q, read, declared, got, got));
            assert(out == set_value(t.stored, before, name@, got));
            assert(sets_read(q, t, read, declared, name@, got, before, out));
            assert(sets_piece(q, t, parts, false, of, n, before, out));
        }
    }
}

/// Where sure, a row of values that may be given is one that KQL says of the text.
pub(in crate::kql) proof fn lemma_picked_means(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    s: Text,
    row: Record,
    picked: Seq<Value>,
)
    requires
        parts.len() > 0,
        all_covered(parts, false),
        !all_plain(parts),
        is_sure(parts, s),
        all_apart(named(parts)),
        t.stored == Map::<Text, Text>::empty(),
        all_given(q, parts, s, picked),
    ensures
        has_match(s, parts, false) ==> exists|pre: Text, of: Seq<Text>| #[trigger]
            is_match(s, parts, false, pre, of) && with_pieces(
                q,
                t,
                parts,
                false,
                row,
                Some(of),
                parts.len(),
                picked_row(parts, row, picked, parts.len()),
            ),
        !has_match(s, parts, false) ==> with_pieces(
            q,
            t,
            parts,
            false,
            row,
            None,
            parts.len(),
            picked_row(parts, row, picked, parts.len()),
        ),
{
    hide(is_match);
    if has_match(s, parts, false) {
        lemma_typed_captures(parts, s);
        let all = regex_matches(
            Dialect::Kusto,
            pattern_of(parts),
            Seq::empty(),
            Case::Exact,
            Asks::First,
            s,
        )->0;
        let o = choose|o: Seq<Text>| #[trigger]
            is_first(scan_bits(parts), is_closed(parts), s, 0, o) && is_match(
                s,
                parts,
                false,
                pre_of(parts, o),
                pieces(parts, o),
            ) && forall|i: int|
                0 <= i < parts.len() && #[trigger] parts[i] is Column ==> named(parts.take(i)).len()
                    + 1 < all[0].groups.len() && all[0].groups[named(parts.take(i)).len() as int
                    + 1] == Some(
                    if is_typed(parts, i) {
                        trimmed_back(trimmed_front(pieces(parts, o)[i]))
                    } else {
                        pieces(parts, o)[i]
                    },
                );
        let of = pieces(parts, o);
        assert forall|i: int| 0 <= i < parts.len() && #[trigger] parts[i] is Column implies taken(
            parts,
            named(parts.take(i)).len() as int,
            s,
        ) == if is_typed(parts, i) {
            trimmed_back(trimmed_front(of[i]))
        } else {
            of[i]
        } by {}
        lemma_picked_pieces(q, t, parts, s, row, picked, Some(of), parts.len());
        assert(is_match(s, parts, false, pre_of(parts, o), of));
    } else {
        lemma_sure_tests(parts, s, false, Asks::First);
        assert forall|k: int| #[trigger] taken(parts, k, s) == Seq::<char>::empty() by {}
        lemma_picked_pieces(q, t, parts, s, row, picked, None, parts.len());
    }
}

// ------------------------------------------------------------------ what a map makes of it
/// What a `map` makes of a row whose columns come to these: the row, or the first stop.
pub(in crate::kql) open spec fn row_made(
    parts: Seq<Piece>,
    row: Record,
    fates: Seq<Fate<Value>>,
) -> Fate<Seq<Record>> {
    match in_order(fates) {
        Ok(values) => Ok(seq![picked_row(parts, row, values, parts.len())]),
        Err(stop) => Err(stop),
    }
}

/// Whether each column comes to something that it may be given.
pub(in crate::kql) open spec fn all_fated(
    q: Asked,
    parts: Seq<Piece>,
    s: Text,
    fates: Seq<Fate<Value>>,
) -> bool {
    &&& fates.len() == named(parts).len()
    &&& forall|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column ==> given(q, parts, s, i)(
            fates[named(parts.take(i)).len() as int],
        )
}

/// The part at a place.
spec fn fate_at(fates: Seq<Fate<Value>>, k: int) -> Fate<Value> {
    fates[k]
}

proof fn lemma_each_of<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        each(n, f) matches Ok(all) ==> all.len() == n && forall|k: int|
            0 <= k < n ==> f(k) == Ok::<T, Stop>(#[trigger] all[k]),
        each(n, f) matches Err(stop) ==> exists|k: int|
            0 <= k < n && #[trigger] f(k) == Err::<T, Stop>(stop),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_of(m, f);
        assert(f(m as int) == f(n - 1));
    }
}

/// Each name has its column.
pub(in crate::kql) proof fn lemma_name_column(parts: Seq<Piece>, n: int, k: int)
    requires
        0 <= n <= parts.len(),
        0 <= k < named(parts.take(n)).len(),
    ensures
        exists|i: int|
            0 <= i < n && #[trigger] parts[i] is Column && named(parts.take(i)).len() == k,
    decreases n,
{
    if n == 0 {
        assert(parts.take(0).len() == 0);
    } else {
        lemma_last_piece(parts, n - 1);
        if k < named(parts.take(n - 1)).len() {
            lemma_name_column(parts, n - 1, k);
        } else {
            assert(parts[n - 1] is Column);
        }
    }
}

/// Where sure, what a `map` makes of a row is what KQL says of its text.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_row_made(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    s: Text,
    fates: Seq<Fate<Value>>,
)
    requires
        p.parts@.len() > 0,
        !p.relaxed,
        all_covered(p.parts@, false),
        !all_plain(p.parts@),
        is_sure(p.parts@, s),
        all_apart(named(p.parts@)),
        t.stored == Map::<Text, Text>::empty(),
        all_fated(q, p.parts@, s, fates),
        p.only ==> has_match(s, p.parts@, false),
    ensures
        parses_text(q, t, p, row, s, row_made(p.parts@, row, fates)),
{
    hide(is_match);
    let parts = p.parts@;
    let f = |i: int| fate_at(fates, i);
    lemma_each_of(fates.len(), f);
    assert(f =~= (|i: int| fates[i]));
    assert(in_order(fates) == each(fates.len(), f));
    match in_order(fates) {
        Ok(values) => {
            assert forall|i: int|
                0 <= i < parts.len() && #[trigger] parts[i] is Column implies given(q, parts, s, i)(
                Ok(values[named(parts.take(i)).len() as int]),
            ) by {
                lemma_name_there(parts, i);
                let k = named(parts.take(i)).len() as int;
                assert(f(k) == Ok::<Value, Stop>(values[k]));
            }
            assert(all_given(q, parts, s, values));
            lemma_picked_means(q, t, parts, s, row, values);
        },
        Err(stop) => {
            assert(exists|k: int|
                0 <= k < fates.len() && #[trigger] fate_at(fates, k) == Err::<Value, Stop>(stop))
                by {
                let w = choose|w: int|
                    0 <= w < fates.len() && #[trigger] f(w) == Err::<Value, Stop>(stop);
                assert(fate_at(fates, w) == Err::<Value, Stop>(stop));
            }
            let k = choose|k: int|
                0 <= k < fates.len() && #[trigger] fate_at(fates, k) == Err::<Value, Stop>(stop);
            assert(parts.take(parts.len() as int) =~= parts);
            lemma_name_column(parts, parts.len() as int, k);
            let i = choose|i: int|
                0 <= i < parts.len() && #[trigger] parts[i] is Column && named(parts.take(i)).len()
                    == k;
            assert(given(q, parts, s, i)(Err(stop)));
            assert(parts[i] matches Piece::Column(_, ty, _) && ty != Type::Str);
            assert(has_match(s, parts, false));
            assert(is_typed(parts, i));
            lemma_typed_captures(parts, s);
            let all = regex_matches(
                Dialect::Kusto,
                pattern_of(parts),
                Seq::empty(),
                Case::Exact,
                Asks::First,
                s,
            )->0;
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(scan_bits(parts), is_closed(parts), s, 0, o) && is_match(
                    s,
                    parts,
                    false,
                    pre_of(parts, o),
                    pieces(parts, o),
                ) && forall|i: int|
                    0 <= i < parts.len() && #[trigger] parts[i] is Column ==> named(
                        parts.take(i),
                    ).len() + 1 < all[0].groups.len() && all[0].groups[named(
                        parts.take(i),
                    ).len() as int + 1] == Some(
                        if is_typed(parts, i) {
                            trimmed_back(trimmed_front(pieces(parts, o)[i]))
                        } else {
                            pieces(parts, o)[i]
                        },
                    );
            let of = pieces(parts, o);
            assert(taken(parts, k, s) == trimmed_back(trimmed_front(of[i])));
            assert(column_stops(q, parts, false, of, stop));
            assert(is_match(s, parts, false, pre_of(parts, o), of));
        },
    }
}

// ------------------------------------------------------------------ what a column's term says
/// Whether a term gives, at a row marked with whether its text has a match, what the column
/// at `i` may be given: asked as a conversion of the profile's `rows` is.
pub(in crate::kql) open spec fn tells_given(
    rows: RowsSay,
    parts: Seq<Piece>,
    i: int,
    text: Term,
    r: Term,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value|
        q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(
            w,
            text,
            at,
            fate(Ok(v)),
        ) && v is Str && is_sure(parts, meant(v)) && has_mark(at, has_match(meant(v), parts, false))
            ==> worth_any(w, r, at, given(q, parts, meant(v), i))
}

/// Of `string` columns, a term that gives what the expression takes is such a one.
pub(in crate::kql) proof fn lemma_tells_plain(
    rows: RowsSay,
    parts: Seq<Piece>,
    i: int,
    text: Term,
    r: Term,
)
    requires
        parts.len() > 0,
        all_plain(parts),
        0 <= i < parts.len(),
        parts[i] is Column,
        tells_column(parts, named(parts.take(i)).len() as int, text, r),
    ensures
        tells_given(rows, parts, i, text, r),
{
    let k = named(parts.take(i)).len() as int;
    assert forall|q: Asked, w: World, at: Scope, v: Value|
        q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(
            w,
            text,
            at,
            fate(Ok(v)),
        ) && v is Str && is_sure(parts, meant(v)) && has_mark(
            at,
            has_match(meant(v), parts, false),
        ) implies worth_any(w, r, at, given(q, parts, meant(v), i)) by {
        let fits = has_match(meant(v), parts, false);
        if !fits {
            lemma_sure_tests(parts, meant(v), false, Asks::First);
            lemma_plain_sure(parts, meant(v));
        }
        assert(taken_of(parts, k, Ok(v)) == Ok::<Value, Stop>(
            Value::Str(taken(parts, k, meant(v))),
        ));
        assert(worth_any(w, r, at, fate(taken_of(parts, k, Ok(v)))));
        assert(is_plain(parts[i]));
        lemma_wider_worth_any(
            w,
            r,
            at,
            fate(taken_of(parts, k, Ok(v))),
            given(q, parts, meant(v), i),
        );
    }
}

/// It is what a `map` of them makes.
pub(in crate::kql) proof fn lemma_picked_over(
    parts: Seq<Piece>,
    row: Record,
    picked: Seq<Value>,
    n: nat,
)
    requires
        n <= parts.len(),
        picked.len() == named(parts).len(),
    ensures
        picked_row(parts, row, picked, n) == over(
            row,
            Seq::new(named(parts.take(n as int)).len(), |k: int| (named(parts)[k], picked[k])),
        ),
    decreases n,
{
    let len = named(parts.take(n as int)).len();
    let all = Seq::new(len, |k: int| (named(parts)[k], picked[k]));
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_picked_over(parts, row, picked, m);
        lemma_last_piece(parts, m as int);
        lemma_first_names(parts, n as int);
        let k = named(parts.take(m as int)).len();
        if let Piece::Column(name, _, _) = parts[n - 1] {
            assert(all.drop_last() =~= Seq::new(k, |k: int| (named(parts)[k], picked[k])));
            assert(named(parts.take(n as int))[k as int] == name@);
            assert(all.last() == (name@, picked[k as int]));
        }
    } else {
        assert(parts.take(0).len() == 0);
        assert(all =~= Seq::empty());
    }
}

/// Where sure, what a typed column takes of a text with a match is a token that scans.
pub(in crate::kql) proof fn lemma_taken_scans(parts: Seq<Piece>, s: Text, i: int)
    requires
        parts.len() > 0,
        all_covered(parts, false),
        !all_plain(parts),
        is_sure(parts, s),
        has_match(s, parts, false),
        is_typed(parts, i),
    ensures
        scans(type_of_piece(parts, i), taken(parts, named(parts.take(i)).len() as int, s)),
        parts[i] matches Piece::Column(_, ty, _) && plain(
            ty,
            taken(parts, named(parts.take(i)).len() as int, s),
        ),
{
    hide(is_match);
    lemma_typed_captures(parts, s);
    let all = regex_matches(
        Dialect::Kusto,
        pattern_of(parts),
        Seq::empty(),
        Case::Exact,
        Asks::First,
        s,
    )->0;
    let o = choose|o: Seq<Text>| #[trigger]
        is_first(scan_bits(parts), is_closed(parts), s, 0, o) && is_match(
            s,
            parts,
            false,
            pre_of(parts, o),
            pieces(parts, o),
        ) && forall|i: int|
            0 <= i < parts.len() && #[trigger] parts[i] is Column ==> named(parts.take(i)).len() + 1
                < all[0].groups.len() && all[0].groups[named(parts.take(i)).len() as int + 1]
                == Some(
                if is_typed(parts, i) {
                    trimmed_back(trimmed_front(pieces(parts, o)[i]))
                } else {
                    pieces(parts, o)[i]
                },
            );
    assert(plain_tokens(parts, o));
    lemma_one(parts, s, o);
    lemma_plain_token_scans(parts, o, i);
    assert(parts[i] is Column);
    assert(taken(parts, named(parts.take(i)).len() as int, s) == token_of(parts, o, i));
}

/// Where a conversion of a token that a typed column can take comes to the same under two
/// askings, what a column may be given under one it may under the other.
pub(in crate::kql) proof fn lemma_fated_alike(
    a: Asked,
    b: Asked,
    parts: Seq<Piece>,
    s: Text,
    fates: Seq<Fate<Value>>,
)
    requires
        parts.len() > 0,
        all_covered(parts, false),
        !all_plain(parts),
        is_sure(parts, s),
        all_fated(a, parts, s, fates),
        forall|i: int, tok: Text|
            is_typed(parts, i) && #[trigger] scans(type_of_piece(parts, i), tok) ==> converted(
                a,
                just(Value::Str(tok)),
                Type::Str,
                type_of_piece(parts, i),
            ) == converted(b, just(Value::Str(tok)), Type::Str, type_of_piece(parts, i)),
    ensures
        all_fated(b, parts, s, fates),
{
    assert forall|i: int| 0 <= i < parts.len() && #[trigger] parts[i] is Column implies given(
        b,
        parts,
        s,
        i,
    )(fates[named(parts.take(i)).len() as int]) by {
        assert(given(a, parts, s, i)(fates[named(parts.take(i)).len() as int]));
        if let Piece::Column(_, ty, _) = parts[i] {
            if ty != Type::Str && has_match(s, parts, false) {
                assert(is_typed(parts, i));
                lemma_taken_scans(parts, s, i);
                assert(type_of_piece(parts, i) == ty);
            }
        }
    }
}

// ------------------------------------------------------------------ what is not sure
/// Whether a term is a box, and nothing else: nobody here says what it gives.
pub(in crate::kql) open spec fn is_box(b: Term) -> bool {
    forall|x: means::Term| #[trigger] says_term(b.formal(), x) ==> x is Opaque
}

/// Whether the first match of the bits has a value that is not plain.
pub(in crate::kql) open spec fn is_guessed(parts: Seq<Piece>, s: Text) -> bool {
    exists|o: Seq<Text>, i: int|
        #![trigger is_first(scan_bits(parts), is_closed(parts), s, 0, o), token_of(parts, o, i)]
        is_first(scan_bits(parts), is_closed(parts), s, 0, o) && is_typed(parts, i) && !plain(
            type_of_piece(parts, i),
            token_of(parts, o, i),
        )
}

/// Of such a text the test is what a box gives, read as a truth value: no answer of its own.
pub(in crate::kql) open spec fn boxes_test(parts: Seq<Piece>, text: Term, r: Predicate) -> bool {
    exists|b: Term| #[trigger]
        is_box(b) && forall|w: World, at: Scope, v: Value, may: Comes|
            #![trigger worth_any(w, text, at, fate(Ok(v))), worth_any(w, b, at, may)]
            worth_any(w, text, at, fate(Ok(v))) && v is Str && is_guessed(parts, meant(v))
                && worth_any(w, b, at, may) ==> may_be(w, r, at, told_truth(may))
}

/// Of such a text the column at `i` is what a box gives where the row's mark is true, and
/// where it is false `""` for a `string` and null for another type.
pub(in crate::kql) open spec fn boxes_column(
    parts: Seq<Piece>,
    i: int,
    text: Term,
    r: Term,
) -> bool {
    &&& exists|b: Term| #[trigger]
        is_box(b) && forall|w: World, at: Scope, v: Value, may: Comes|
            #![trigger worth_any(w, text, at, fate(Ok(v))), worth_any(w, b, at, may)]
            worth_any(w, text, at, fate(Ok(v))) && v is Str && is_guessed(parts, meant(v))
                && has_mark(at, true) && worth_any(w, b, at, may) ==> worth_any(w, r, at, may)
    &&& forall|w: World, at: Scope, v: Value| #[trigger]
        worth_any(w, text, at, fate(Ok(v))) && v is Str && is_guessed(parts, meant(v)) && has_mark(
            at,
            false,
        ) ==> worth_any(w, r, at, just(no_value(type_of_piece(parts, i))))
}

/// What a column has where its row has no match.
pub(in crate::kql) open spec fn no_value(ty: Type) -> Value {
    if ty == Type::Str {
        Value::Str(Seq::empty())
    } else {
        Value::Missing
    }
}

/// A test and columns that give no value of their own to a row whose first match has a value
/// that is not plain.
pub(in crate::kql) open spec fn guesses_nothing(
    parts: Seq<Piece>,
    text: Term,
    r: (Predicate, Seq<(String, Term)>),
) -> bool {
    &&& boxes_test(parts, text, r.0)
    &&& forall|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column ==> boxes_column(
            parts,
            i,
            text,
            r.1[named(parts.take(i)).len() as int].1,
        )
}

/// Two splits of which neither is tried before the other are one.
proof fn lemma_first_alike(
    bits: Seq<Bit>,
    closed: bool,
    s: Text,
    at: nat,
    a: Seq<Text>,
    b: Seq<Text>,
)
    requires
        reaches(bits, closed, s, at, a),
        reaches(bits, closed, s, at, b),
        !sooner(bits, a, b),
        !sooner(bits, b, a),
    ensures
        a == b,
    decreases bits.len(),
{
    if bits.len() == 0 {
        assert(a =~= b);
    } else {
        assert(a[0].len() == b[0].len());
        assert(a[0] == b[0]);
        lemma_first_alike(bits.skip(1), closed, s, at + a[0].len(), a.skip(1), b.skip(1));
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    }
}

/// What the module takes for a typed column is the token of the first match, sure or not.
pub(in crate::kql) proof fn lemma_token_of_first(parts: Seq<Piece>, s: Text, o: Seq<Text>, i: int)
    requires
        parts.len() > 0,
        all_covered(parts, false),
        !all_plain(parts),
        is_first(scan_bits(parts), is_closed(parts), s, 0, o),
        is_typed(parts, i),
    ensures
        taken(parts, named(parts.take(i)).len() as int, s) == token_of(parts, o, i),
{
    let (bits, closed) = (scan_bits(parts), is_closed(parts));
    lemma_captured(bits, closed, s);
    let all = regex_matches(
        Dialect::Kusto,
        pattern_of(parts),
        Seq::empty(),
        Case::Exact,
        Asks::First,
        s,
    )->0;
    assert(all.len() > 0);
    let groups = all[0].groups;
    let x = choose|x: Seq<Text>| #[trigger]
        is_first(bits, closed, s, 0, x) && holds_parts(bits, groups, x);
    lemma_first_alike(bits, closed, s, 0, x, o);
    assert(parts[i] is Column);
    lemma_column_group(parts, i);
    let at = group_bit(parts, i);
    assert(is_group(bits[at]));
    assert(groups[number_of_bit(bits, at) as int] == Some(o[at]));
}

} // verus!
