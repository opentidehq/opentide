//! `parse` with typed columns, of the patterns that are proved (`sure::takes_typed`): the
//! pattern, the test and the columns. It writes what `parse::typed_columns` writes.
//!
//! Verus: pending #5243

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, both, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lazy::{Bit, bit_text, body, shapes, shapes_plain};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::test;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case as Cased, Dialect as Read, Span as Spanned};

use super::parse::{boxed, marked, plain_shape, shaped, token};
use crate::esql::value::is_space;
use crate::exabeam::glyphs::characters;
#[cfg(verus_keep_ghost)]
use crate::form::Op;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::captured::{has_mark, hidden, lemma_mark_read, sets_given};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::parsed::{
    digit_run, guid_bare, has_match, is_decimal_digit, may_stop, texts_from, white_alone,
    without_sign,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::texts::text_of as meant;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::values::{as_written, asks, converted};
#[cfg(verus_keep_ghost)]
use crate::kql::own::constant_in;
#[cfg(verus_keep_ghost)]
use crate::kql::parse::names_texts;
use crate::kql::parse::{Written, group, group_at, piece};
#[cfg(verus_keep_ghost)]
use crate::kql::patterned::reach_fits;
#[cfg(verus_keep_ghost)]
use crate::kql::patterned::{
    all_plain, bits_from, column_types, covered_type, fate, fitting, has_blank, has_gap, is_closed,
    is_plain, is_sought, kind_of, lemma_again, lemma_closed_text, lemma_last_piece, lemma_one_text,
    lemma_prefix, named, pattern_of, piece_bits, said_of, scan_bits, taken, taken_of, takes_group,
    tests_fit, truth,
};
#[cfg(verus_keep_ghost)]
use crate::kql::rows::no_constant;
#[cfg(verus_keep_ghost)]
use crate::kql::scanned::{
    all_scannable, apart, behind, is_typed, plain, plain_exponent, plain_mantissa, plain_real,
    plain_whole, token_blind, token_char,
};
#[cfg(verus_keep_ghost)]
use crate::kql::scanned::{token_of, type_of_piece};
#[cfg(verus_keep_ghost)]
use crate::kql::sure::{
    all_covered, given, is_sure, lemma_name_there, lemma_sure_tests, lemma_taken_scans,
    none_lettered, takes_typed, tells_given,
};
#[cfg(verus_keep_ghost)]
use crate::kql::sure::{
    boxes_column, boxes_test, guesses_nothing, is_box, is_guessed, lemma_token_of_first, no_value,
};
#[cfg(verus_keep_ghost)]
use crate::kql::texts::reads::{lemma_single, lemma_text_worth};
use crate::kql::tree::{Parse, Piece};
use crate::kql::types::Type;
#[cfg(verus_keep_ghost)]
use crate::made::cases_say;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, compares, each as each_made, op_says, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, plainly};
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::exact::comes_to;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, all_of, drawn as drawn_truths, in_order as in_truths, joined_all, lemma_all_comes,
    lemma_literal_comes, lemma_not_comes, may_be, not_of, only, turned,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_bool_worth_any, lemma_choose_worth_any, lemma_truth_may_be, lemma_usual_test_may_be,
    lemma_wider_may_be, lemma_wider_worth_any, usual_test,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, chooses, chosen, compared, drawn, in_order, just, told_truth, told_value, tried,
    worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{as_truth, comes, lemma_gives_comes};
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lazy::{is_first, reaches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;

verus! {

// ------------------------------------------------------------------ the shapes
/// The shape of a certain value of a type.
pub(super) open spec fn shape_of(ty: Type) -> Text {
    match ty {
        Type::Long => r"^[-+]?[0-9]{1,18}$"@,
        Type::Int => r"^[-+]?[0-9]{1,9}$"@,
        Type::Real => r"^[-+]?([0-9]{1,15}|[0-9]{0,15}\.[0-9]{1,15})([eE]([-+][0-9]{1,2}|[0-9]{2}))?$"@,
        Type::Bool => r"^(?:[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?[0-9]{1,18})$"@,
        _ => r"^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$"@,
    }
}

/// A run of digits is one to `opentide-semantics`, whose words these are.
proof fn lemma_digits_alike(t: Text)
    requires
        digit_run(t),
    ensures
        shapes::digit_run(t),
{
    assert forall|k: int| 0 <= k < t.len() implies shapes::is_decimal_digit(#[trigger] t[k]) by {
        assert(is_decimal_digit(t[k]));
    }
}

/// The same of a whole number.
proof fn lemma_whole_alike(t: Text, most: int)
    requires
        plain_whole(t, most),
    ensures
        shapes::plain_whole(t, most),
{
    assert(shapes::without_sign(t) =~= without_sign(t));
    lemma_digits_alike(without_sign(t));
}

/// The same of what stands before an exponent.
proof fn lemma_mantissa_alike(t: Text)
    requires
        plain_mantissa(t),
    ensures
        shapes::plain_mantissa(t),
{
    if digit_run(t) && t.len() <= 15 {
        lemma_digits_alike(t);
    } else {
        let d = choose|d: int|
            0 <= d <= 15 && d < t.len() && #[trigger] t[d] == '.' && (forall|k: int|
                0 <= k < d ==> is_decimal_digit(#[trigger] t[k])) && digit_run(t.skip(d + 1))
                && t.len() - d - 1 <= 15;
        lemma_digits_alike(t.skip(d + 1));
        assert forall|k: int| 0 <= k < d implies shapes::is_decimal_digit(#[trigger] t[k]) by {
            assert(is_decimal_digit(t[k]));
        }
    }
}

/// The same of a real.
proof fn lemma_real_alike(t: Text)
    requires
        plain_real(t),
    ensures
        shapes::plain_real(t),
{
    let u = without_sign(t);
    assert(shapes::without_sign(t) =~= u);
    if plain_mantissa(u) {
        lemma_mantissa_alike(u);
    } else {
        let at = choose|at: int|
            0 <= at <= u.len() && plain_mantissa(#[trigger] u.take(at)) && plain_exponent(
                u.skip(at),
            );
        let e = u.skip(at);
        lemma_mantissa_alike(u.take(at));
        if e[1] == '+' || e[1] == '-' {
            lemma_digits_alike(e.skip(2));
        } else {
            lemma_digits_alike(e.skip(1));
        }
        assert(shapes::plain_exponent(e));
    }
}

/// A plain token has the shape of its type.
pub(super) proof fn lemma_plain_shape(ty: Type, t: Text)
    requires
        covered_type(ty),
        plain(ty, t),
    ensures
        said_of(shape_of(ty), t) is True,
{
    if ty == Type::Long || ty == Type::Int {
        let most: nat = if ty == Type::Long {
            18
        } else {
            9
        };
        lemma_whole_alike(t, most as int);
        shapes::lemma_whole_matches(most, Asks::Part, t);
        assert(shape_of(ty) == if most == 18 {
            shapes::long_shape()
        } else {
            shapes::int_shape()
        });
    } else if ty == Type::Guid {
        assert(shapes::guid_bare(t)) by {
            assert forall|k: int| 0 <= k < 36 implies if k == 8 || k == 13 || k == 18 || k == 23 {
                #[trigger] t[k] == '-'
            } else {
                shapes::is_hex_character(t[k])
            } by {
                assert(guid_bare(t));
            }
        }
        shapes::lemma_guid_matches(Asks::Part, t);
        assert(shape_of(ty) == shapes::guid_shape());
    } else if ty == Type::Bool {
        if plain_whole(t, 18) {
            lemma_whole_alike(t, 18);
        }
        shapes::lemma_bool_matches(Asks::Part, t);
        assert(shape_of(ty) == shapes::bool_shape());
    } else {
        lemma_real_alike(t);
        shapes::lemma_real_matches(Asks::Part, t);
        assert(shape_of(ty) == shapes::real_shape());
    }
}

/// The groups that the pattern has of the types' tokens.
pub(super) proof fn lemma_token_texts(ty: Type)
    ensures
        ty == Type::Int || ty == Type::Long ==> "((?:"@ + r"[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)"@
            + "))"@ == bit_text(Bit::Token(kind_of(ty))),
        ty == Type::Real ==> "((?:"@
            + r"[-+]?(?:0[xX][0-9a-fA-F]*|(?:[0-9]*\.)?[0-9]+(?:[eE][-+]?[0-9]*)?|[Ii][Nn][Ff]|[Nn][Aa][Nn])"@
            + "))"@ == bit_text(Bit::Token(kind_of(ty))),
        ty == Type::Bool ==> "((?:"@
            + r"[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)"@ + "))"@
            == bit_text(Bit::Token(kind_of(ty))),
        ty == Type::Guid ==> "((?:"@ + r"\{?[-0-9A-Fa-f]{32,}\}?"@ + "))"@ == bit_text(
            Bit::Token(kind_of(ty)),
        ),
{
    reveal_strlit("((?:");
    reveal_strlit("))");
    if ty == Type::Int || ty == Type::Long {
        reveal_strlit(r"[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)");
        assert("((?:"@ + r"[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)"@ + "))"@ =~= bit_text(
            Bit::Token(kind_of(ty)),
        ));
    } else if ty == Type::Real {
        reveal_strlit(
            r"[-+]?(?:0[xX][0-9a-fA-F]*|(?:[0-9]*\.)?[0-9]+(?:[eE][-+]?[0-9]*)?|[Ii][Nn][Ff]|[Nn][Aa][Nn])",
        );
        reveal_with_fuel(opentide_semantics::lazy::word_text, 4);
        assert("((?:"@
            + r"[-+]?(?:0[xX][0-9a-fA-F]*|(?:[0-9]*\.)?[0-9]+(?:[eE][-+]?[0-9]*)?|[Ii][Nn][Ff]|[Nn][Aa][Nn])"@
            + "))"@ =~= bit_text(Bit::Token(kind_of(ty))));
    } else if ty == Type::Bool {
        reveal_strlit(r"[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)");
        reveal_with_fuel(opentide_semantics::lazy::word_text, 6);
        assert("((?:"@ + r"[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)"@
            + "))"@ =~= bit_text(Bit::Token(kind_of(ty))));
    } else if ty == Type::Guid {
        reveal_strlit(r"\{?[-0-9A-Fa-f]{32,}\}?");
        assert("((?:"@ + r"\{?[-0-9A-Fa-f]{32,}\}?"@ + "))"@ =~= bit_text(Bit::Token(kind_of(ty))));
    }
}

// ------------------------------------------------------------------ the pieces and their names
/// A taken typed pattern has a column that is no text.
pub(super) proof fn lemma_typed_not_texts(parts: Seq<Piece>, columns: Seq<(String, Type)>)
    requires
        !all_plain(parts),
        all_scannable(parts),
        forall|i: int|
            0 <= i < parts.len() ==> (#[trigger] parts[i] matches Piece::Column(_, read, declared)
                ==> read == declared),
        names_texts(columns, parts),
    ensures
        !(forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).1 == Type::Str),
{
    let i = choose|i: int| 0 <= i < parts.len() && !is_plain(#[trigger] parts[i]);
    assert(parts[i] matches Piece::Column(_, read, _) && read != Type::Str);
    lemma_last_piece(parts, i);
    lemma_prefix(parts, i + 1);
    let k = named(parts.take(i)).len() as int;
    assert(column_types(parts)[k] == column_types(parts.take(i + 1))[k]);
    assert(columns[k].1 != Type::Str);
}

/// Each column before a piece stands before the next one that is set.
proof fn lemma_names_before(parts: Seq<Piece>, i: int)
    requires
        0 <= i < parts.len(),
    ensures
        forall|j: int|
            0 <= j < i && #[trigger] parts[j] is Column ==> named(parts.take(j)).len() < named(
                parts.take(i),
            ).len(),
{
    assert forall|j: int| 0 <= j < i && #[trigger] parts[j] is Column implies named(
        parts.take(j),
    ).len() < named(parts.take(i)).len() by {
        assert(parts.take(i).take(j) =~= parts.take(j));
        assert(parts.take(i)[j] == parts[j]);
        lemma_name_there(parts.take(i), j);
    }
}

/// What is said of the columns that are set holds with one piece more.
#[verifier::spinoff_prover]
proof fn lemma_one_more_set(
    rows: RowsSay,
    parts: Seq<Piece>,
    text: Term,
    before: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    i: int,
    good: bool,
)
    requires
        0 <= i < parts.len(),
        before.len() == named(parts.take(i)).len(),
        if parts[i] is Column {
            set.len() == before.len() + 1 && set.drop_last() == before && set.last().0@ == named(
                parts,
            )[before.len() as int] && (good ==> tells_given(rows, parts, i, text, set.last().1)
                && boxes_column(parts, i, text, set.last().1))
        } else {
            set == before
        },
        forall|j: int| 0 <= j < before.len() ==> (#[trigger] before[j]).0@ == named(parts)[j],
        good ==> forall|j: int|
            0 <= j < i && #[trigger] parts[j] is Column ==> tells_given(
                rows,
                parts,
                j,
                text,
                before[named(parts.take(j)).len() as int].1,
            ),
        good ==> forall|j: int|
            0 <= j < i && #[trigger] parts[j] is Column ==> boxes_column(
                parts,
                j,
                text,
                before[named(parts.take(j)).len() as int].1,
            ),
    ensures
        forall|j: int| 0 <= j < set.len() ==> (#[trigger] set[j]).0@ == named(parts)[j],
        good ==> forall|j: int|
            0 <= j < i + 1 && #[trigger] parts[j] is Column ==> tells_given(
                rows,
                parts,
                j,
                text,
                set[named(parts.take(j)).len() as int].1,
            ),
        good ==> forall|j: int|
            0 <= j < i + 1 && #[trigger] parts[j] is Column ==> boxes_column(
                parts,
                j,
                text,
                set[named(parts.take(j)).len() as int].1,
            ),
{
    hide(tells_given);
    hide(boxes_column);
    hide(named);
    lemma_names_before(parts, i);
    assert forall|j: int| 0 <= j < before.len() implies #[trigger] set[j] == before[j] by {
        if parts[i] is Column {
            assert(set.drop_last()[j] == set[j]);
        }
    }
    assert forall|j: int| 0 <= j < i && #[trigger] parts[j] is Column implies set[named(
        parts.take(j),
    ).len() as int] == before[named(parts.take(j)).len() as int] by {}
}

} // verus!

// ------------------------------------------------------------------ what is taken
/// The texts from a piece on, as one.
#[verus_spec(r =>
    ensures
        r@ == texts_from(parts@, from as int),
)]
fn texts_at(parts: &[Piece], from: usize) -> Vec<char> {
    let mut all: Vec<char> = Vec::new();
    let mut i = from;
    proof! { assert(all@ + texts_from(parts@, from as int) =~= texts_from(parts@, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            texts_from(parts@, from as int) == all@ + texts_from(parts@, i as int),
        ensures
            texts_from(parts@, i as int) == Seq::<char>::empty(),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let next = match &parts[i] {
            Piece::Text(next) => characters(next),
            _ => {
                break;
            }
        };
        let mut j = 0;
        proof_decl! { let ghost had = all@; }
        proof! { assert(had + next@.take(0) =~= had); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= next@.len(),
                all@ == had + next@.take(j as int),
            decreases next@.len() - j,
        ))]
        while j < next.len() {
            all.push(next[j]);
            proof! { assert(all@ =~= had + next@.take(j + 1)); }
            j += 1;
        }
        proof! {
            assert(next@.take(j as int) =~= next@);
            assert(had + texts_from(parts@, i as int) =~= all@ + texts_from(parts@, i + 1));
        }
        i += 1;
    }
    proof! { assert(all@ + Seq::<char>::empty() =~= all@); }
    all
}

/// Whether nothing behind a typed column keeps it from being taken.
#[verus_spec(r =>
    ensures
        r ==> (b@.len() > 0 ==> !token_char(b@[0]) && !(white_alone(b@) && b@ != seq![' '])
            && !((b@[0] as u32) >= 128 && !unicode_space(b@[0]))),
        !r ==> b@.len() > 0 && (token_char(b@[0]) || (white_alone(b@) && b@ != seq![' ']) || ((
        b@[0] as u32) >= 128 && !unicode_space(b@[0]))),
)]
fn is_behind(b: &[char]) -> bool {
    if b.is_empty() {
        return true;
    }
    let first = b[0];
    if matches!(first, 'a'..='z' | 'A'..='Z' | '0'..='9' | '+' | '-' | '.' | '{' | '}' | '_')
        || first as u32 >= 128 && !is_space(first)
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            i <= b@.len(),
            forall|k: int| 0 <= k < i ==> unicode_space(#[trigger] b@[k]),
        ensures
            i <= b@.len(),
            i == b@.len() ==> white_alone(b@),
            i < b@.len() ==> !unicode_space(b@[i as int]),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        if !is_space(b[i]) {
            break;
        }
        i += 1;
    }
    if i < b.len() {
        proof! { assert(!white_alone(b@)); }
        return true;
    }
    let one = b.len() == 1 && first == ' ';
    proof! {
        if one {
            assert(b@ =~= seq![' ']);
        }
        if b@ == seq![' '] {
            assert(b@.len() == 1 && b@[0] == ' ');
        }
    }
    one
}

/// Whether the pattern is one of those with typed columns that are proved.
#[verus_spec(r =>
    ensures
        r == takes_typed(parts@, relaxed),
)]
pub(super) fn takes(parts: &[Piece], relaxed: bool) -> bool {
    if relaxed {
        return false;
    }
    let mut typed = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            !relaxed,
            typed == !all_plain(parts@.take(i as int)),
            forall|j: int|
                0 <= j < i ==> match #[trigger] parts@[j] {
                    Piece::Skip => true,
                    Piece::Text(t) => t@.len() > 0,
                    Piece::Column(_, read, declared) => read == declared && (read == Type::Str
                        || covered_type(read)),
                    Piece::Unread => false,
                },
            forall|j: int|
                0 <= j < i && #[trigger] is_typed(parts@, j) ==> {
                    &&& j + 1 < parts@.len() ==> parts@[j + 1] is Text || (parts@[j + 1] is Skip && (j
                        + 2 < parts@.len() ==> parts@[j + 2] is Text))
                    &&& behind(parts@, j).len() > 0 ==> {
                        let b = behind(parts@, j);
                        !token_char(b[0]) && !(white_alone(b) && b != seq![' ']) && !((b[0] as u32)
                            >= 128 && !unicode_space(b[0]))
                    }
                },
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        proof_decl! { let ghost was = typed; }
        match &parts[i] {
            Piece::Skip => {}
            Piece::Text(of) => {
                if characters(of).is_empty() {
                    proof! { assert(parts@[i as int] matches Piece::Text(t) && t@.len() == 0); }
                    return false;
                }
            }
            Piece::Column(_, read, declared) => {
                let (read, declared) = (*read, *declared);
                if !read.is(declared) {
                    proof! { assert(parts@[i as int] matches Piece::Column(_, r, d) && r != d); }
                    return false;
                }
                if !read.is(Type::Str) {
                    if !matches!(
                        read,
                        Type::Int | Type::Long | Type::Bool | Type::Guid | Type::Real
                    ) {
                        proof! { assert(parts@[i as int] is Column); }
                        return false;
                    }
                    proof! { assert(is_typed(parts@, i as int)); }
                    let mut from = i + 1;
                    if i + 1 < parts.len() {
                        match &parts[i + 1] {
                            Piece::Text(_) => {}
                            Piece::Skip => {
                                from = i + 2;
                                if i + 2 < parts.len() && !matches!(parts[i + 2], Piece::Text(_)) {
                                    return false;
                                }
                            }
                            _ => {
                                return false;
                            }
                        }
                    }
                    let b = texts_at(parts, from);
                    proof! {
                        assert(b@ == behind(parts@, i as int));
                    }
                    if !is_behind(&b) {
                        return false;
                    }
                    typed = true;
                }
            }
            Piece::Unread => {
                return false;
            }
        }
        proof! {
            let (now, next) = (parts@.take(i as int), parts@.take(i + 1));
            assert(next =~= now.push(parts@[i as int]));
            if !all_plain(now) {
                let j = choose|j: int| 0 <= j < now.len() && !is_plain(#[trigger] now[j]);
                assert(next[j] == now[j]);
            }
            if !is_plain(parts@[i as int]) {
                assert(next[i as int] == parts@[i as int]);
            }
            assert(all_plain(next) == (all_plain(now) && is_plain(parts@[i as int])));
        }
        i += 1;
    }
    proof! { assert(parts@.take(i as int) =~= parts@); }
    typed
}

verus! {

// ------------------------------------------------------------------ the pattern
/// Bits are written one after another.
proof fn lemma_body_add(a: Seq<Bit>, b: Seq<Bit>)
    ensures
        body(a + b, false) == body(a, false) + body(b, false),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(body(a, false) + body(b, false) =~= body(b, false));
    } else {
        lemma_body_add(a.skip(1), b);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert((a + b)[0] == a[0]);
        assert(body(a + b, false) =~= body(a, false) + body(b, false));
    }
}

proof fn lemma_body_one(bit: Bit)
    ensures
        body(seq![bit], false) == bit_text(bit),
{
    reveal_with_fuel(body, 2);
    assert(seq![bit].skip(1) =~= Seq::<Bit>::empty());
    assert(body(seq![bit], false) =~= bit_text(bit));
}

} // verus!

/// The group of a typed column, with what stands before it and behind it.
#[verus_spec(
    requires
        n < parts@.len(),
        parts@[n as int] matches Piece::Column(_, t, _) && t == ty && covered_type(ty),
    ensures
        final(text)@ == old(text)@ + body(piece_bits(parts@, n as int), false),
)]
fn write_typed(parts: &[Piece], n: usize, ty: Type, text: &mut String) {
    proof_decl! {
        let ghost start = text@;
        let ghost mut done = Seq::<Bit>::empty();
    }
    proof! { assert(start + body(done, false) =~= start); }
    if !ty.is(Type::Guid) {
        proof! {
            reveal_strlit(r"\s*");
            assert(r"\s*"@ =~= bit_text(Bit::Blank));
        }
        text.push_str(r"\s*");
        proof! {
            lemma_body_add(done, seq![Bit::Blank]);
            lemma_body_one(Bit::Blank);
            done = done + seq![Bit::Blank];
            assert(text@ =~= start + body(done, false));
        }
    }
    proof_decl! { let ghost middle = text@; }
    let of = token(ty);
    text.push_str("((?:");
    text.push_str(of);
    text.push_str("))");
    proof! {
        assert(text@ =~= middle + ("((?:"@ + of@ + "))"@));
        let bit = Bit::Token(kind_of(ty));
        lemma_body_add(done, seq![bit]);
        lemma_body_one(bit);
        done = done + seq![bit];
        assert(text@ =~= start + body(done, false));
    }
    let len = parts.len();
    if !(ty.is(Type::Guid) && n + 1 == len) {
        let next = texts_at(parts, n + 1);
        let space = next.len() == 1 && next[0] == ' ';
        proof_decl! { let ghost before = text@; }
        proof! {
            if space {
                assert(next@ =~= seq![' ']);
            }
            reveal_strlit(r"[^\S ]*?");
            reveal_strlit(r"\s*?");
            assert(r"[^\S ]*?"@ =~= bit_text(Bit::Gap(true)));
            assert(r"\s*?"@ =~= bit_text(Bit::Gap(false)));
        }
        text.push_str(if space { r"[^\S ]*?" } else { r"\s*?" });
        proof! {
            let bit = Bit::Gap(space);
            lemma_body_add(done, seq![bit]);
            lemma_body_one(bit);
            done = done + seq![bit];
            assert(text@ =~= start + body(done, false));
        }
    }
    proof! { assert(done =~= piece_bits(parts@, n as int)); }
}

/// The pattern of the parts, which is `scanning`'s, and its columns.
#[verus_spec(r =>
    requires
        parts@.len() > 0,
        takes_typed(parts@, false),
    ensures
        r.is_of(parts@),
)]
pub(super) fn writer(parts: &[Piece]) -> Written {
    let mut text = String::new();
    text.push_str("(?s)^");
    let mut columns: Vec<(String, Type)> = Vec::new();
    let mut stops = false;
    proof_decl! { let ghost mut bits = Seq::<Bit>::empty(); }
    proof! { assert(text@ =~= "(?s)^"@ + body(bits, false)); }
    if matches!(parts[0], Piece::Text(_)) {
        proof! {
            reveal_strlit(".*?");
            assert(".*?"@ =~= bit_text(Bit::Any));
        }
        text.push_str(".*?");
        proof! {
            lemma_body_add(bits, seq![Bit::Any]);
            lemma_body_one(Bit::Any);
            bits = bits + seq![Bit::Any];
            assert(text@ =~= "(?s)^"@ + body(bits, false));
        }
    }
    proof! { assert(bits + bits_from(parts@, 0) =~= scan_bits(parts@)); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            takes_typed(parts@, false),
            stops == may_stop(parts@.take(n as int)),
            names_texts(columns@, parts@.take(n as int)),
            text@ == "(?s)^"@ + body(bits, false),
            bits + bits_from(parts@, n as int) == scan_bits(parts@),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof_decl! { let ghost (had, before) = (text@, bits); }
        let part = &parts[n];
        stops = match part {
            Piece::Skip => true,
            Piece::Text(_) => stops,
            _ => false,
        };
        let mut typed = None;
        #[expect(
            clippy::collapsible_if,
            reason = "Verus has no `let` in a longer condition"
        )]
        if let Piece::Column(_, ty, _) = part {
            if !ty.is(Type::Str) {
                typed = Some(*ty);
            }
        }
        proof! { assert(parts@[n as int] == *part); }
        match typed {
            Some(ty) => {
                write_typed(parts, n, ty, &mut text);
            }
            None => {
                let spaced = group_at(parts, n);
                let _written = piece(part, spaced, &mut text);
                proof! {
                    assert(_written);
                    assert(is_plain(*part));
                    let one = piece_bits(parts@, n as int);
                    assert(one =~= seq![one[0]]);
                    assert(text@ == had + bit_text(one[0]));
                    lemma_body_one(one[0]);
                }
            }
        }
        if let Piece::Column(name, ty, _) = part {
            columns.push((name.clone(), *ty));
        }
        proof! {
            lemma_last_piece(parts@, n as int);
            lemma_body_add(before, piece_bits(parts@, n as int));
            bits = before + piece_bits(parts@, n as int);
            assert(text@ =~= "(?s)^"@ + body(bits, false));
            assert(bits_from(parts@, n as int) == piece_bits(parts@, n as int) + bits_from(
                parts@,
                n + 1,
            ));
            assert(bits + bits_from(parts@, n + 1) =~= before + bits_from(parts@, n as int));
        }
        n += 1;
    }
    proof! {
        assert(parts@.take(n as int) =~= parts@);
        assert(bits_from(parts@, n as int) =~= Seq::<Bit>::empty());
        assert(bits =~= scan_bits(parts@));
        reveal_strlit("$");
        lemma_closed_text(bits);
    }
    if !stops {
        text.push('$');
    }
    proof! { assert(text@ =~= pattern_of(parts@)); }
    Written {
        text,
        case: Case::Exact,
        columns,
    }
}

verus! {

// ------------------------------------------------------------------ what sure comes to
/// What a test of a text by a shape comes to.
pub(super) open spec fn of_shape(shape: Text, g: Fate<Value>) -> May {
    |t: Fate<Said>|
        match g {
            Ok(v) => t == Ok::<Said, Stop>(
                if said_of(shape, v->Str_0) is True {
                    Said::True
                } else {
                    Said::False
                },
            ),
            Err(stop) => t == Err::<Said, Stop>(stop),
        }
}

/// The test that the code makes of a text by a shape.
pub(super) proof fn lemma_shaped(
    w: World,
    r: Predicate,
    x: Term,
    op: Op,
    values: Seq<Term>,
    at: Scope,
    g: Fate<Value>,
    shape: Text,
)
    requires
        op matches Op::Regex(case, dialect, flags, span) && case.formal() == Cased::Exact.formal()
            && dialect is Kusto && flags@.len() == 0 && span is Part,
        compares(r.formal(), x.formal(), op, each_made(values), Said::False.formal()),
        values.len() == 1,
        forall|y: means::Term| #[trigger]
            says_term(values[0].formal(), y) ==> y == means::Term::Const(Value::Str(shape)),
        g matches Ok(v) ==> v is Str,
        worth_any(w, x, at, fate(g)),
    ensures
        may_be(w, r, at, of_shape(shape, g)),
{
    let is = fate(g);
    let out = of_shape(shape, g);
    let pattern = Value::Str(shape);
    let b = seq![just(pattern)];
    let flags = match op {
        Op::Regex(_, _, flags, _) => flags@,
        _ => arbitrary(),
    };
    assert(flags =~= Seq::empty());
    let how = means::Op::Regex(
        means::Choice::Set(Read::Kusto),
        Seq::empty(),
        means::Choice::Set(Spanned::Part),
    );
    Read::Kusto.lemma_reads();
    Spanned::Part.lemma_reads();
    Cased::Exact.lemma_reads();
    assert(op_says(op, how) && case_says(op, means::Choice::Set(Cased::Exact)));
    lemma_text_worth(w, values[0], at, shape);
    let p = usual_test(how, Cased::Exact, Said::False);
    lemma_usual_test_may_be(w, r, x, op, values, Said::False, how, Cased::Exact, at, is, b);
    let may = tried(w.env, w.module.tokenizers, p, is, b);
    assert forall|t: Fate<Said>| #[trigger] may(t) implies out(t) by {
        let (h, fates) = choose|h: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger is(h), drawn(b, fates)]
            is(h) && drawn(b, fates) && t == compared(
                w.env,
                w.module.tokenizers,
                p,
                h,
                in_order(fates),
            );
        assert(b[0](fates[0]));
        lemma_single(fates);
        assert(in_order(fates) == Ok::<Seq<Value>, Stop>(seq![pattern]));
        if let Ok(v) = g {
            lemma_one_text(w, p, how, v->Str_0, shape);
        }
    }
    lemma_wider_may_be(w, r, at, may, out);
}

/// What is certain of a row comes to: a value where its text is one, and true where that
/// has a match. Where its text stops, a value or that stop.
pub(super) open spec fn sure_may(parts: Seq<Piece>, f: Fate<Value>) -> May {
    |t: Fate<Said>|
        match f {
            Ok(v) => t is Ok && (has_match(meant(v), parts, false) ==> t == Ok::<Said, Stop>(
                Said::True,
            )),
            Err(stop) => t is Ok || t == Err::<Said, Stop>(stop),
        }
}

proof fn lemma_each_or(n: nat, f: spec_fn(int) -> Fate<Said>, stop: Stop)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) is Ok || f(i) == Err::<Said, Stop>(stop),
    ensures
        each(n, f) is Ok || each(n, f) == Err::<Seq<Said>, Stop>(stop),
    decreases n,
{
    reveal_with_fuel(each, 2);
    if n > 0 {
        lemma_each_or((n - 1) as nat, f, stop);
        assert(f(n - 1) is Ok || f(n - 1) == Err::<Said, Stop>(stop));
    }
}

/// Whether a condition is a part of what is certain.
spec fn shape_fits(parts: Seq<Piece>, text: Term, p: Predicate) -> bool {
    forall|w: World, at: Scope, f: Fate<Value>| #[trigger]
        worth_any(w, text, at, fate(f)) && (f matches Ok(v) ==> v is Str && is_sure(
            parts,
            meant(v),
        )) && all_covered(parts, false) ==> may_be(w, p, at, sure_may(parts, f))
}

/// A column of a typed pattern, the term of its group and what is certain of a row.
spec fn is_column(
    parts: Seq<Piece>,
    i: int,
    ty: Type,
    text: Term,
    got: Term,
    sure: Predicate,
) -> bool {
    &&& parts.len() > 0
    &&& !all_plain(parts)
    &&& all_covered(parts, false)
    &&& 0 <= i < parts.len()
    &&& parts[i] matches Piece::Column(_, t, _) && t == ty
    &&& takes_group(parts, named(parts.take(i)).len() as int, text, got)
    &&& shape_fits(parts, text, sure)
}

/// The shape of a typed column's group is such a part.
proof fn lemma_shape_fits(parts: Seq<Piece>, i: int, text: Term, got: Term, p: Predicate)
    requires
        parts.len() > 0,
        !all_plain(parts),
        is_typed(parts, i),
        takes_group(parts, named(parts.take(i)).len() as int, text, got),
        parts[i] matches Piece::Column(_, ty, _) && forall|w: World, at: Scope, g: Fate<Value>|
         #[trigger]
            worth_any(w, got, at, fate(g)) && (g matches Ok(v) ==> v is Str) ==> may_be(
                w,
                p,
                at,
                of_shape(shape_of(ty), g),
            ),
    ensures
        shape_fits(parts, text, p),
{
    let k = named(parts.take(i)).len() as int;
    assert forall|w: World, at: Scope, f: Fate<Value>| #[trigger]
        worth_any(w, text, at, fate(f)) && (f matches Ok(v) ==> v is Str && is_sure(
            parts,
            meant(v),
        )) && all_covered(parts, false) implies may_be(w, p, at, sure_may(parts, f)) by {
        let g = taken_of(parts, k, f);
        assert(worth_any(w, got, at, fate(g)));
        if let Piece::Column(_, ty, _) = parts[i] {
            let may = of_shape(shape_of(ty), g);
            assert(may_be(w, p, at, may));
            assert forall|t: Fate<Said>| #[trigger] may(t) implies sure_may(parts, f)(t) by {
                if let Ok(v) = f {
                    if has_match(meant(v), parts, false) {
                        lemma_taken_scans(parts, meant(v), i);
                        lemma_plain_shape(ty, taken(parts, k, meant(v)));
                    }
                }
            }
            lemma_wider_may_be(w, p, at, may, sure_may(parts, f));
        }
    }
}

proof fn lemma_each_ok(n: nat, f: spec_fn(int) -> Fate<Said>)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i)) is Ok,
    ensures
        each(n, f) == Ok::<Seq<Said>, Stop>(Seq::new(n, |i: int| f(i)->Ok_0)),
    decreases n,
{
    let of = Seq::new(n, |i: int| f(i)->Ok_0);
    reveal_with_fuel(each, 2);
    if n == 0 {
        assert(of =~= Seq::<Said>::empty());
    } else {
        let less = Seq::new((n - 1) as nat, |i: int| f(i)->Ok_0);
        lemma_each_ok((n - 1) as nat, f);
        assert(f(n - 1) is Ok);
        assert(less.push(f(n - 1)->Ok_0) =~= of);
    }
}

/// All of some such parts is what is certain.
proof fn lemma_all_sure(
    w: World,
    parts: Seq<Piece>,
    text: Term,
    shapes: Seq<Predicate>,
    sure: Predicate,
    at: Scope,
    f: Fate<Value>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(sure.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                shapes,
                ps,
            )),
        forall|j: int| 0 <= j < shapes.len() ==> shape_fits(parts, text, #[trigger] shapes[j]),
        worth_any(w, text, at, fate(f)),
        f matches Ok(v) ==> v is Str && is_sure(parts, meant(v)),
        all_covered(parts, false),
    ensures
        may_be(w, sure, at, sure_may(parts, f)),
{
    let may = Seq::new(shapes.len(), |j: int| sure_may(parts, f));
    let out = all_of(may);
    assert forall|j: int| 0 <= j < shapes.len() implies may_be(
        w,
        #[trigger] shapes[j],
        at,
        sure_may(parts, f),
    ) by {
        assert(shape_fits(parts, text, shapes[j]));
    }
    assert forall|p: means::Predicate| #[trigger] says(sure.formal(), p) implies comes_to(
        w,
        p,
        at,
        out,
    ) by {
        let ps = p->All_0;
        assert forall|j: int| 0 <= j < ps.len() implies comes_to(
            w,
            #[trigger] ps[j],
            at,
            may[j],
        ) by {
            assert(says(shapes[j].formal(), ps[j]));
            assert(may_be(w, shapes[j], at, sure_may(parts, f)));
        }
        lemma_all_comes(w, ps, at, may);
    }
    assert forall|t: Fate<Said>| #[trigger] out(t) implies sure_may(parts, f)(t) by {
        let fates = choose|fates: Seq<Fate<Said>>| #[trigger]
            drawn_truths(may, fates) && t == joined_all(fates);
        if let Ok(v) = f {
            let n = fates.len();
            let each_one = |j: int| fates[j];
            assert forall|j: int| 0 <= j < n implies (#[trigger] each_one(j)) is Ok by {
                assert(may[j](fates[j]));
            }
            lemma_each_ok(n, each_one);
            let said = Seq::new(n, |j: int| each_one(j)->Ok_0);
            if has_match(meant(v), parts, false) {
                assert forall|j: int| 0 <= j < said.len() implies #[trigger] said[j]
                    == Said::True by {
                    assert(may[j](fates[j]));
                }
                assert(!said.contains(Said::False));
                assert(!said.contains(Said::Unknown));
            }
        } else if let Err(stop) = f {
            let n = fates.len();
            let each_one = |j: int| fates[j];
            assert forall|j: int| 0 <= j < n implies (#[trigger] each_one(j)) is Ok || each_one(j)
                == Err::<Said, Stop>(stop) by {
                assert(may[j](fates[j]));
            }
            lemma_each_or(n, each_one, stop);
            assert(in_truths(fates) == each(n, each_one));
        }
    }
    lemma_wider_may_be(w, sure, at, out, sure_may(parts, f));
}

/// What `all` of two comes to.
spec fn two(g: Fate<Said>, h: Fate<Said>) -> Fate<Said> {
    match both(g, h) {
        Ok((x, y)) => Ok(all(seq![x, y])),
        Err(stop) => Err(stop),
    }
}

proof fn lemma_both(w: World, a: Predicate, b: Predicate, r: Predicate, at: Scope, x: May, y: May)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![a, b],
                ps,
            )),
        may_be(w, a, at, x),
        may_be(w, b, at, y),
    ensures
        may_be(w, r, at, all_of(seq![x, y])),
{
    let may = seq![x, y];
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        all_of(may),
    ) by {
        let ps = p->All_0;
        assert forall|j: int| 0 <= j < ps.len() implies comes_to(
            w,
            #[trigger] ps[j],
            at,
            may[j],
        ) by {
            assert(says(seq![a, b][j].formal(), ps[j]));
        }
        lemma_all_comes(w, ps, at, may);
    }
}

proof fn lemma_two(x: May, y: May, t: Fate<Said>) -> (r: (Fate<Said>, Fate<Said>))
    requires
        all_of(seq![x, y])(t),
    ensures
        x(r.0),
        y(r.1),
        t == two(r.0, r.1),
{
    let may = seq![x, y];
    let fates = choose|fates: Seq<Fate<Said>>| #[trigger]
        drawn_truths(may, fates) && t == joined_all(fates);
    assert(may[0](fates[0]) && may[1](fates[1]));
    assert(fates.len() == 2);
    reveal_with_fuel(each, 3);
    match both(fates[0], fates[1]) {
        Err(stop) => {
            assert(in_truths(fates) == Err::<Seq<Said>, Stop>(stop));
        },
        Ok((a, b)) => {
            assert(Seq::<Said>::empty().push(a).push(b) =~= seq![a, b]);
            assert(in_truths(fates) == Ok::<Seq<Said>, Stop>(seq![a, b]));
        },
    }
    assert(t == two(fates[0], fates[1]));
    (fates[0], fates[1])
}

proof fn lemma_all_values(x: Said, y: Said)
    ensures
        x == Said::True && y == Said::True ==> all(seq![x, y]) == Said::True,
        x == Said::False || y == Said::False ==> all(seq![x, y]) == Said::False,
{
    let s = seq![x, y];
    assert(s[0] == x && s[1] == y);
    if x == Said::True && y == Said::True {
        assert(!s.contains(Said::False));
        assert(!s.contains(Said::Unknown));
    }
    if x == Said::False || y == Said::False {
        assert(s.contains(Said::False));
    }
}

/// A truth value written as a term.
proof fn lemma_said(w: World, x: Term, lit: Predicate, of: Said, at: Scope)
    requires
        forall|y: means::Term| #[trigger]
            says_term(x.formal(), y) ==> (y matches means::Term::Bool(q) && says(lit.formal(), *q)),
        forall|p: means::Predicate| #[trigger]
            says(lit.formal(), p) ==> p == means::Predicate::Lit(of),
    ensures
        worth_any(w, x, at, told_value(only(of))),
{
    assert forall|p: means::Predicate| #[trigger] says(lit.formal(), p) implies comes_to(
        w,
        p,
        at,
        only(of),
    ) by {
        lemma_literal_comes(w, of, at);
    }
    lemma_bool_worth_any(w, x, lit, at, only(of));
}

/// The test of a row: true where it has a match, for it is certain there, and else false.
proof fn lemma_typed_fits(
    w: World,
    parts: Seq<Piece>,
    text: Term,
    at: Scope,
    f: Fate<Value>,
    matched: Predicate,
    sure: Predicate,
    yes: Predicate,
    boxed: Term,
    sound: Term,
    lit_true: Predicate,
    unsound: Term,
    lit_false: Predicate,
    picked: Term,
    r: Predicate,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![matched, sure],
                ps,
            )),
        forall|y: means::Term| #[trigger]
            says_term(sound.formal(), y) ==> (y matches means::Term::Bool(q) && says(
                lit_true.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(lit_true.formal(), p) ==> p == means::Predicate::Lit(Said::True),
        forall|y: means::Term| #[trigger]
            says_term(unsound.formal(), y) ==> (y matches means::Term::Bool(q) && says(
                lit_false.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(lit_false.formal(), p) ==> p == means::Predicate::Lit(Said::False),
        forall|x: means::Term| #[trigger]
            says_term(picked.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                seq![(yes, sound), (matched, boxed)],
                ps,
            ) && (o matches Some(y) && says_term(unsound.formal(), *y))),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(t) && says_term(
                picked.formal(),
                t,
            )),
        may_be(w, matched, at, truth(fitting(parts, false, f))),
        may_be(w, sure, at, sure_may(parts, f)),
    ensures
        may_be(w, r, at, truth(fitting(parts, false, f))),
{
    let found = fitting(parts, false, f);
    let x = truth(found);
    let y = sure_may(parts, f);
    let both = all_of(seq![x, y]);
    let any: Comes = |g: Fate<Value>| true;
    let yes_value = told_value(only(Said::True));
    let no_value = told_value(only(Said::False));
    lemma_both(w, matched, sure, yes, at, x, y);
    lemma_said(w, sound, lit_true, Said::True, at);
    lemma_said(w, unsound, lit_false, Said::False, at);
    assert(worth_any(w, boxed, at, any)) by {
        reveal(comes);
    }
    let may = seq![(both, yes_value), (x, any)];
    let cases = seq![(yes, sound), (matched, boxed)];
    assert forall|i: int| 0 <= i < cases.len() implies may_be(
        w,
        (#[trigger] cases[i]).0,
        at,
        may[i].0,
    ) && worth_any(w, cases[i].1, at, may[i].1) by {}
    lemma_choose_worth_any(w, picked, cases, Some(unsound), at, may, Some(no_value));
    let out = chosen(may, Some(no_value));
    lemma_truth_may_be(w, r, picked, at, out);
    assert forall|t: Fate<Said>| #[trigger] told_truth(out)(t) implies x(t) by {
        let g = choose|g: Fate<Value>| #[trigger] out(g) && t == as_truth(g);
        reveal_with_fuel(chooses, 3);
        let rest = may.drop_first();
        assert(rest[0] == may[1]);
        assert(rest.drop_first().len() == 0);
        assert forall|a: Fate<Said>| #[trigger] both(a) implies a == found by {
            let (m, h) = lemma_two(x, y, a);
            if let Ok(v) = f {
                lemma_all_values(m->Ok_0, h->Ok_0);
            }
        }
        match f {
            Err(stop) => {},
            Ok(v) => {},
        }
    }
    lemma_wider_may_be(w, r, at, told_truth(out), x);
}

/// What two cases choose, where the first holds of a row with a match and no other does.
proof fn lemma_chosen_two(
    sound: May,
    unsound: May,
    first: Comes,
    second: Comes,
    other: Option<Comes>,
    fits: bool,
    g: Fate<Value>,
)
    requires
        forall|a: Fate<Said>| #[trigger]
            sound(a) ==> a == Ok::<Said, Stop>(
                if fits {
                    Said::True
                } else {
                    Said::False
                },
            ),
        forall|a: Fate<Said>| #[trigger] unsound(a) ==> a == Ok::<Said, Stop>(Said::False),
        chooses(seq![(sound, first), (unsound, second)], other, g),
    ensures
        fits ==> first(g),
        !fits ==> match other {
            Some(may) => may(g),
            None => g == Ok::<Value, Stop>(Value::Missing),
        },
{
    let may = seq![(sound, first), (unsound, second)];
    reveal_with_fuel(chooses, 3);
    let rest = may.drop_first();
    assert(rest[0] == may[1]);
    assert(rest.drop_first().len() == 0);
}

/// The two conditions of a column's term.
proof fn lemma_conditions(
    w: World,
    mark: Predicate,
    sure: Predicate,
    not: Predicate,
    yes: Predicate,
    no: Predicate,
    at: Scope,
    fits: bool,
    y: May,
)
    requires
        has_mark(at, fits),
        may_be(w, sure, at, y),
        forall|p: means::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means::Predicate::Truth(
                means::Term::Field(hidden(), None),
            ),
        forall|p: means::Predicate| #[trigger]
            says(not.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                sure.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, sure],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, not],
                ps,
            )),
    ensures
        may_be(
            w,
            yes,
            at,
            all_of(
                seq![
                    truth(
                        Ok(
                            if fits {
                                Truth::True
                            } else {
                                Truth::False
                            },
                        ),
                    ),
                    y,
                ],
            ),
        ),
        may_be(
            w,
            no,
            at,
            all_of(
                seq![
                    truth(
                        Ok(
                            if fits {
                                Truth::True
                            } else {
                                Truth::False
                            },
                        ),
                    ),
                    not_of(y),
                ],
            ),
        ),
{
    let m = truth(
        Ok(
            if fits {
                Truth::True
            } else {
                Truth::False
            },
        ),
    );
    let ny = not_of(y);
    lemma_mark_read(w, mark, at, fits);
    assert forall|p: means::Predicate| #[trigger] says(not.formal(), p) implies comes_to(
        w,
        p,
        at,
        ny,
    ) by {
        lemma_not_comes(w, *p->Not_0, at, y);
    }
    lemma_both(w, mark, sure, yes, at, m, y);
    lemma_both(w, mark, not, no, at, m, ny);
}

/// The value of a column's first case is what the row may be given, where it has a match.
proof fn lemma_value_first(
    rows: RowsSay,
    q: Asked,
    w: World,
    at: Scope,
    got: Term,
    value: Term,
    ty: Type,
    tok: Text,
    fits: bool,
    goal: Comes,
    first: Comes,
)
    requires
        q.rows == rows,
        asks(q, w, at),
        worth_any(w, got, at, just(Value::Str(tok))),
        ty == Type::Str ==> value.formal() == got.formal(),
        ty != Type::Str ==> forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, got, at, may)
                ==> worth_any(
                w,
                value,
                at,
                as_written(converted(q, may, Type::Str, ty), Type::Str, ty, None),
            ),
        fits && ty == Type::Str ==> goal == just(Value::Str(tok)),
        fits && ty != Type::Str ==> forall|g: Fate<Value>| #[trigger]
            as_written(converted(q, just(Value::Str(tok)), Type::Str, ty), Type::Str, ty, None)(g)
                ==> goal(g),
        fits ==> first == goal,
        !fits ==> forall|g: Fate<Value>| #[trigger] first(g),
    ensures
        worth_any(w, value, at, first),
{
    if !fits {
        reveal(comes);
    } else if ty != Type::Str {
        let conv = as_written(
            converted(q, just(Value::Str(tok)), Type::Str, ty),
            Type::Str,
            ty,
            None,
        );
        assert(worth_any(w, value, at, conv));
        lemma_wider_worth_any(w, value, at, conv, goal);
    }
}

/// What the two conditions come to, at a row whose text is sure.
proof fn lemma_outcomes(parts: Seq<Piece>, f: Fate<Value>, fits: bool) -> (r: (May, May))
    requires
        f matches Ok(v) && fits == has_match(meant(v), parts, false),
    ensures
        r.0 == all_of(
            seq![
                truth(
                    Ok(
                        if fits {
                            Truth::True
                        } else {
                            Truth::False
                        },
                    ),
                ),
                sure_may(parts, f),
            ],
        ),
        r.1 == all_of(
            seq![
                truth(
                    Ok(
                        if fits {
                            Truth::True
                        } else {
                            Truth::False
                        },
                    ),
                ),
                not_of(sure_may(parts, f)),
            ],
        ),
        forall|a: Fate<Said>| #[trigger]
            (r.0)(a) ==> a == Ok::<Said, Stop>(
                if fits {
                    Said::True
                } else {
                    Said::False
                },
            ),
        forall|a: Fate<Said>| #[trigger] (r.1)(a) ==> a == Ok::<Said, Stop>(Said::False),
{
    let m = truth(
        Ok(
            if fits {
                Truth::True
            } else {
                Truth::False
            },
        ),
    );
    let y = sure_may(parts, f);
    let (sound, unsound) = (all_of(seq![m, y]), all_of(seq![m, not_of(y)]));
    assert forall|a: Fate<Said>| #[trigger] sound(a) implies a == Ok::<Said, Stop>(
        if fits {
            Said::True
        } else {
            Said::False
        },
    ) by {
        let (b, c) = lemma_two(m, y, a);
        lemma_all_values(b->Ok_0, c->Ok_0);
    }
    assert forall|a: Fate<Said>| #[trigger] unsound(a) implies a == Ok::<Said, Stop>(
        Said::False,
    ) by {
        let (b, c) = lemma_two(m, not_of(y), a);
        let h = choose|h: Fate<Said>| #[trigger] y(h) && c == turned(h);
        lemma_all_values(b->Ok_0, c->Ok_0);
    }
    (sound, unsound)
}

/// A column's term, from what its two cases come to.
proof fn lemma_assembled(
    w: World,
    r: Term,
    at: Scope,
    yes: Predicate,
    no: Predicate,
    value: Term,
    boxed: Term,
    none: Option<Term>,
    sound: May,
    unsound: May,
    first: Comes,
    fits: bool,
    goal: Comes,
)
    requires
        may_be(w, yes, at, sound),
        may_be(w, no, at, unsound),
        worth_any(w, value, at, first),
        forall|a: Fate<Said>| #[trigger]
            sound(a) ==> a == Ok::<Said, Stop>(
                if fits {
                    Said::True
                } else {
                    Said::False
                },
            ),
        forall|a: Fate<Said>| #[trigger] unsound(a) ==> a == Ok::<Said, Stop>(Said::False),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                seq![(yes, value), (no, boxed)],
                ps,
            ) && match (none, o) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
        none matches Some(n) ==> forall|y: means::Term| #[trigger]
            says_term(n.formal(), y) ==> y == means::Term::Const(Value::Str(Seq::empty())),
        fits ==> first == goal,
        !fits && none is Some ==> goal(Ok::<Value, Stop>(Value::Str(Seq::empty()))),
        !fits && none is None ==> goal(Ok::<Value, Stop>(Value::Missing)),
    ensures
        worth_any(w, r, at, goal),
{
    let any: Comes = |g: Fate<Value>| true;
    assert(worth_any(w, boxed, at, any)) by {
        reveal(comes);
    }
    let other: Option<Comes> = match none {
        Some(_) => Some(just(Value::Str(Seq::empty()))),
        None => None,
    };
    if let Some(n) = none {
        lemma_text_worth(w, n, at, Seq::empty());
        assert forall|x: means::Term| #[trigger] says_term(n.formal(), x) implies comes(
            w,
            x,
            at,
            just(Value::Str(Seq::empty())),
        ) by {
            lemma_gives_comes(w, x, at, Value::Str(Seq::empty()));
        }
    }
    let may = seq![(sound, first), (unsound, any)];
    let cases = seq![(yes, value), (no, boxed)];
    assert forall|j: int| 0 <= j < cases.len() implies may_be(
        w,
        (#[trigger] cases[j]).0,
        at,
        may[j].0,
    ) && worth_any(w, cases[j].1, at, may[j].1) by {}
    lemma_choose_worth_any(w, r, cases, none, at, may, other);
    let out = chosen(may, other);
    assert forall|g: Fate<Value>| #[trigger] out(g) implies goal(g) by {
        lemma_chosen_two(sound, unsound, first, any, other, fits, g);
    }
    lemma_wider_worth_any(w, r, at, out, goal);
}

/// A column's term: what the row may be given, where it has a match and is certain there,
/// and what stands where there is none.
#[verifier::spinoff_prover]
proof fn lemma_typed_tells(
    rows: RowsSay,
    parts: Seq<Piece>,
    i: int,
    text: Term,
    got: Term,
    value: Term,
    mark: Predicate,
    sure: Predicate,
    not: Predicate,
    yes: Predicate,
    no: Predicate,
    boxed: Term,
    none: Option<Term>,
    r: Term,
)
    requires
        parts.len() > 0,
        !all_plain(parts),
        all_covered(parts, false),
        0 <= i < parts.len(),
        parts[i] is Column,
        shape_fits(parts, text, sure),
        takes_group(parts, named(parts.take(i)).len() as int, text, got),
        parts[i] matches Piece::Column(_, ty, _) && (ty == Type::Str ==> value.formal()
            == got.formal() && (none matches Some(n) && forall|y: means::Term| #[trigger]
            says_term(n.formal(), y) ==> y == means::Term::Const(Value::Str(Seq::empty())))) && (ty
            != Type::Str ==> none is None && forall|q: Asked, w: World, at: Scope, may: Comes|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, got, at, may)
                ==> worth_any(
                w,
                value,
                at,
                as_written(converted(q, may, Type::Str, ty), Type::Str, ty, None),
            )),
        forall|p: means::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means::Predicate::Truth(
                means::Term::Field(hidden(), None),
            ),
        forall|p: means::Predicate| #[trigger]
            says(not.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                sure.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, sure],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, not],
                ps,
            )),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                seq![(yes, value), (no, boxed)],
                ps,
            ) && match (none, o) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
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
        let s = meant(v);
        let fits = has_match(s, parts, false);
        let f = Ok::<Value, Stop>(v);
        let tok = taken(parts, k, s);
        let goal = given(q, parts, s, i);
        let m = truth(
            Ok(
                if fits {
                    Truth::True
                } else {
                    Truth::False
                },
            ),
        );
        let y = sure_may(parts, f);
        assert(may_be(w, sure, at, y)) by {
            assert(shape_fits(parts, text, sure));
        }
        lemma_conditions(w, mark, sure, not, yes, no, at, fits, y);
        let any: Comes = |g: Fate<Value>| true;
        let first: Comes = if fits {
            goal
        } else {
            any
        };
        assert(fate(taken_of(parts, k, f)) =~= just(Value::Str(tok)));
        assert(worth_any(w, got, at, just(Value::Str(tok))));
        if let Piece::Column(_, ty, _) = parts[i] {
            lemma_value_first(rows, q, w, at, got, value, ty, tok, fits, goal, first);
        }
        if !fits {
            lemma_sure_tests(parts, s, false, Asks::First);
            assert(tok =~= Seq::<char>::empty());
        }
        let (sound, unsound) = lemma_outcomes(parts, f, fits);
        lemma_assembled(w, r, at, yes, no, value, boxed, none, sound, unsound, first, fits, goal);
    }
}

// ------------------------------------------------------------------ what is not sure boxes
/// A run of digits to `opentide-semantics` is one here.
proof fn lemma_digits_back(t: Text)
    requires
        shapes::digit_run(t),
    ensures
        digit_run(t),
{
    assert forall|k: int| 0 <= k < t.len() implies is_decimal_digit(#[trigger] t[k]) by {
        assert(shapes::is_decimal_digit(t[k]));
    }
}

/// The same of a whole number.
proof fn lemma_whole_back(t: Text, most: int)
    requires
        shapes::plain_whole(t, most),
    ensures
        plain_whole(t, most),
{
    assert(shapes::without_sign(t) =~= without_sign(t));
    lemma_digits_back(without_sign(t));
}

/// The same of what stands before an exponent.
proof fn lemma_mantissa_back(t: Text)
    requires
        shapes::plain_mantissa(t),
    ensures
        plain_mantissa(t),
{
    if shapes::digit_run(t) && t.len() <= 15 {
        lemma_digits_back(t);
    } else {
        let d = choose|d: int|
            0 <= d <= 15 && d < t.len() && #[trigger] t[d] == '.' && (forall|k: int|
                0 <= k < d ==> shapes::is_decimal_digit(#[trigger] t[k])) && shapes::digit_run(
                t.skip(d + 1),
            ) && t.len() - d - 1 <= 15;
        lemma_digits_back(t.skip(d + 1));
        assert forall|k: int| 0 <= k < d implies is_decimal_digit(#[trigger] t[k]) by {
            assert(shapes::is_decimal_digit(t[k]));
        }
    }
}

/// The same of a real.
proof fn lemma_real_back(t: Text)
    requires
        shapes::plain_real(t),
    ensures
        plain_real(t),
{
    let u = without_sign(t);
    assert(shapes::without_sign(t) =~= u);
    if shapes::plain_mantissa(u) {
        lemma_mantissa_back(u);
    } else {
        let at = choose|at: int|
            0 <= at <= u.len() && shapes::plain_mantissa(#[trigger] u.take(at))
                && shapes::plain_exponent(u.skip(at));
        let e = u.skip(at);
        lemma_mantissa_back(u.take(at));
        if e[1] == '+' || e[1] == '-' {
            lemma_digits_back(e.skip(2));
        } else {
            lemma_digits_back(e.skip(1));
        }
        assert(plain_exponent(e));
    }
}

/// What has the shape of a type is plain.
proof fn lemma_shape_plain(ty: Type, t: Text)
    requires
        covered_type(ty),
        said_of(shape_of(ty), t) is True,
    ensures
        plain(ty, t),
{
    if ty == Type::Long || ty == Type::Int {
        let most: nat = if ty == Type::Long {
            18
        } else {
            9
        };
        assert(shape_of(ty) == if most == 18 {
            shapes::long_shape()
        } else {
            shapes::int_shape()
        });
        shapes_plain::lemma_whole_plain(most, Asks::Part, t);
        lemma_whole_back(t, most as int);
    } else if ty == Type::Guid {
        assert(shape_of(ty) == shapes::guid_shape());
        shapes_plain::lemma_guid_plain(Asks::Part, t);
        assert(guid_bare(t)) by {
            assert(shapes::guid_bare(t));
        }
    } else if ty == Type::Bool {
        assert(shape_of(ty) == shapes::bool_shape());
        shapes_plain::lemma_bool_plain(Asks::Part, t);
        if shapes::plain_whole(t, 18) {
            lemma_whole_back(t, 18);
        }
    } else {
        assert(shape_of(ty) == shapes::real_shape());
        shapes_plain::lemma_real_plain(Asks::Part, t);
        lemma_real_back(t);
    }
}

/// False and nothing else.
spec fn untrue() -> May {
    |t: Fate<Said>| t == Ok::<Said, Stop>(Said::False)
}

/// Whether a condition is the shape test of the column at `c`.
spec fn guards(parts: Seq<Piece>, text: Term, c: int, p: Predicate) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth_any(w, text, at, fate(Ok(v))) && v is Str ==> may_be(
            w,
            p,
            at,
            of_shape(
                shape_of(type_of_piece(parts, c)),
                Ok(Value::Str(taken(parts, named(parts.take(c)).len() as int, meant(v)))),
            ),
        )
}

/// Each of some conditions is the shape test of the column that `cols` says.
spec fn all_guarded(parts: Seq<Piece>, text: Term, shapes: Seq<Predicate>, cols: Seq<int>) -> bool {
    &&& cols.len() == shapes.len()
    &&& forall|j: int|
        0 <= j < shapes.len() ==> is_typed(parts, #[trigger] cols[j]) && guards(
            parts,
            text,
            cols[j],
            shapes[j],
        )
}

/// Whether a condition is false of every text whose first match has a value that is not
/// plain.
spec fn false_where_guessed(parts: Seq<Piece>, text: Term, p: Predicate) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth_any(w, text, at, fate(Ok(v))) && v is Str && is_guessed(parts, meant(v)) ==> may_be(
            w,
            p,
            at,
            untrue(),
        )
}

/// The column at `i`, of this type, and a condition that is false where it must be.
spec fn is_boxed(parts: Seq<Piece>, i: int, ty: Type, text: Term, sure: Predicate) -> bool {
    &&& 0 <= i < parts.len()
    &&& parts[i] matches Piece::Column(_, t, _) && t == ty
    &&& false_where_guessed(parts, text, sure)
}

/// With a shape test for each typed column, what is certain is false where a value is not
/// plain, whatever the other tests say.
proof fn lemma_none_sure(
    w: World,
    parts: Seq<Piece>,
    text: Term,
    shapes: Seq<Predicate>,
    cols: Seq<int>,
    sure: Predicate,
    at: Scope,
    v: Value,
)
    requires
        parts.len() > 0,
        !all_plain(parts),
        all_covered(parts, false),
        forall|p: means::Predicate| #[trigger]
            says(sure.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                shapes,
                ps,
            )),
        all_guarded(parts, text, shapes, cols),
        forall|c: int| #[trigger] is_typed(parts, c) ==> cols.contains(c),
        worth_any(w, text, at, fate(Ok(v))),
        v is Str,
        is_guessed(parts, meant(v)),
    ensures
        may_be(w, sure, at, untrue()),
{
    let text_of_row = meant(v);
    let (o, i) = choose|o: Seq<Text>, i: int|
        #![trigger is_first(scan_bits(parts), is_closed(parts), text_of_row, 0, o), token_of(parts, o, i)]
        is_first(scan_bits(parts), is_closed(parts), text_of_row, 0, o) && is_typed(parts, i)
            && !plain(type_of_piece(parts, i), token_of(parts, o, i));
    lemma_token_of_first(parts, text_of_row, o, i);
    assert(cols.contains(i));
    let j = choose|j: int| 0 <= j < cols.len() && cols[j] == i;
    let may = Seq::new(
        shapes.len(),
        |k: int|
            of_shape(
                shape_of(type_of_piece(parts, cols[k])),
                Ok(Value::Str(taken(parts, named(parts.take(cols[k])).len() as int, text_of_row))),
            ),
    );
    let out = all_of(may);
    assert forall|k: int| 0 <= k < shapes.len() implies may_be(
        w,
        #[trigger] shapes[k],
        at,
        may[k],
    ) by {
        assert(guards(parts, text, cols[k], shapes[k]));
    }
    assert forall|p: means::Predicate| #[trigger] says(sure.formal(), p) implies comes_to(
        w,
        p,
        at,
        out,
    ) by {
        let ps = p->All_0;
        assert forall|k: int| 0 <= k < ps.len() implies comes_to(
            w,
            #[trigger] ps[k],
            at,
            may[k],
        ) by {
            assert(says(shapes[k].formal(), ps[k]));
            assert(may_be(w, shapes[k], at, may[k]));
        }
        lemma_all_comes(w, ps, at, may);
    }
    assert forall|t: Fate<Said>| #[trigger] out(t) implies untrue()(t) by {
        let fates = choose|fates: Seq<Fate<Said>>| #[trigger]
            drawn_truths(may, fates) && t == joined_all(fates);
        let n = fates.len();
        let each_one = |k: int| fates[k];
        assert forall|k: int| 0 <= k < n implies (#[trigger] each_one(k)) is Ok by {
            assert(may[k](fates[k]));
        }
        lemma_each_ok(n, each_one);
        let said = Seq::new(n, |k: int| each_one(k)->Ok_0);
        assert(may[j](fates[j]));
        let tok = taken(parts, named(parts.take(i)).len() as int, text_of_row);
        let ty = type_of_piece(parts, i);
        if said_of(shape_of(ty), tok) is True {
            lemma_shape_plain(ty, tok);
        }
        assert(said[j] == Said::False);
        assert(said.contains(Said::False));
    }
    lemma_wider_may_be(w, sure, at, out, untrue());
}

/// The test of a row whose first match has a value that is not plain is the box's.
proof fn lemma_boxed_test(
    w: World,
    at: Scope,
    may: Comes,
    matched: Predicate,
    sure: Predicate,
    yes: Predicate,
    boxed: Term,
    sound: Term,
    lit_true: Predicate,
    unsound: Term,
    lit_false: Predicate,
    picked: Term,
    r: Predicate,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![matched, sure],
                ps,
            )),
        forall|y: means::Term| #[trigger]
            says_term(sound.formal(), y) ==> (y matches means::Term::Bool(q) && says(
                lit_true.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(lit_true.formal(), p) ==> p == means::Predicate::Lit(Said::True),
        forall|y: means::Term| #[trigger]
            says_term(unsound.formal(), y) ==> (y matches means::Term::Bool(q) && says(
                lit_false.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(lit_false.formal(), p) ==> p == means::Predicate::Lit(Said::False),
        forall|x: means::Term| #[trigger]
            says_term(picked.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                seq![(yes, sound), (matched, boxed)],
                ps,
            ) && (o matches Some(y) && says_term(unsound.formal(), *y))),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(t) && says_term(
                picked.formal(),
                t,
            )),
        may_be(w, matched, at, truth(Ok(Truth::True))),
        may_be(w, sure, at, untrue()),
        worth_any(w, boxed, at, may),
    ensures
        may_be(w, r, at, told_truth(may)),
{
    let x = truth(Ok(Truth::True));
    let y = untrue();
    let both = all_of(seq![x, y]);
    let yes_value = told_value(only(Said::True));
    let no_value = told_value(only(Said::False));
    lemma_both(w, matched, sure, yes, at, x, y);
    lemma_said(w, sound, lit_true, Said::True, at);
    lemma_said(w, unsound, lit_false, Said::False, at);
    let mays = seq![(both, yes_value), (x, may)];
    let cases = seq![(yes, sound), (matched, boxed)];
    assert forall|i: int| 0 <= i < cases.len() implies may_be(
        w,
        (#[trigger] cases[i]).0,
        at,
        mays[i].0,
    ) && worth_any(w, cases[i].1, at, mays[i].1) by {}
    lemma_choose_worth_any(w, picked, cases, Some(unsound), at, mays, Some(no_value));
    let out = chosen(mays, Some(no_value));
    lemma_truth_may_be(w, r, picked, at, out);
    assert forall|t: Fate<Said>| #[trigger] told_truth(out)(t) implies told_truth(may)(t) by {
        let g = choose|g: Fate<Value>| #[trigger] out(g) && t == as_truth(g);
        reveal_with_fuel(chooses, 3);
        let rest = mays.drop_first();
        assert(rest[0] == mays[1]);
        assert(rest.drop_first().len() == 0);
        assert forall|a: Fate<Said>| #[trigger] both(a) implies a == Ok::<Said, Stop>(
            Said::False,
        ) by {
            let (m, h) = lemma_two(x, y, a);
            lemma_all_values(m->Ok_0, h->Ok_0);
        }
        assert(may(g));
    }
    lemma_wider_may_be(w, r, at, told_truth(out), told_truth(may));
}

/// A column's term where what is certain is false: the box where the row's mark is true, and
/// what stands where there is none.
#[verifier::spinoff_prover]
proof fn lemma_boxed_column(
    parts: Seq<Piece>,
    i: int,
    ty: Type,
    text: Term,
    value: Term,
    mark: Predicate,
    sure: Predicate,
    not: Predicate,
    yes: Predicate,
    no: Predicate,
    boxed: Term,
    none: Option<Term>,
    r: Term,
)
    requires
        is_boxed(parts, i, ty, text, sure),
        is_box(boxed),
        ty == Type::Str ==> (none matches Some(n) && forall|y: means::Term| #[trigger]
            says_term(n.formal(), y) ==> y == means::Term::Const(Value::Str(Seq::empty()))),
        ty != Type::Str ==> none is None,
        forall|p: means::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means::Predicate::Truth(
                means::Term::Field(hidden(), None),
            ),
        forall|p: means::Predicate| #[trigger]
            says(not.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                sure.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, sure],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, not],
                ps,
            )),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                seq![(yes, value), (no, boxed)],
                ps,
            ) && match (none, o) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
    ensures
        boxes_column(parts, i, text, r),
{
    assert forall|w: World, at: Scope, v: Value, may: Comes|
        #![trigger worth_any(w, text, at, fate(Ok(v))), worth_any(w, boxed, at, may)]
        worth_any(w, text, at, fate(Ok(v))) && v is Str && is_guessed(parts, meant(v)) && has_mark(
            at,
            true,
        ) && worth_any(w, boxed, at, may) implies worth_any(w, r, at, may) by {
        assert(may_be(w, sure, at, untrue()));
        lemma_boxed_chosen(w, at, true, mark, sure, not, yes, no, value, boxed, none, r, may);
    }
    assert forall|w: World, at: Scope, v: Value| #[trigger]
        worth_any(w, text, at, fate(Ok(v))) && v is Str && is_guessed(parts, meant(v)) && has_mark(
            at,
            false,
        ) implies worth_any(w, r, at, just(no_value(type_of_piece(parts, i)))) by {
        assert(may_be(w, sure, at, untrue()));
        let any: Comes = |g: Fate<Value>| true;
        assert(worth_any(w, boxed, at, any)) by {
            reveal(comes);
        }
        lemma_boxed_chosen(w, at, false, mark, sure, not, yes, no, value, boxed, none, r, any);
        assert(type_of_piece(parts, i) == ty);
        if let Some(n) = none {
            lemma_text_worth(w, n, at, Seq::empty());
        }
    }
}

/// What the two cases of a column choose, where what is certain is false.
proof fn lemma_boxed_chosen(
    w: World,
    at: Scope,
    fits: bool,
    mark: Predicate,
    sure: Predicate,
    not: Predicate,
    yes: Predicate,
    no: Predicate,
    value: Term,
    boxed: Term,
    none: Option<Term>,
    r: Term,
    may: Comes,
)
    requires
        has_mark(at, fits),
        may_be(w, sure, at, untrue()),
        worth_any(w, boxed, at, may),
        none matches Some(n) ==> forall|y: means::Term| #[trigger]
            says_term(n.formal(), y) ==> y == means::Term::Const(Value::Str(Seq::empty())),
        forall|p: means::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means::Predicate::Truth(
                means::Term::Field(hidden(), None),
            ),
        forall|p: means::Predicate| #[trigger]
            says(not.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                sure.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, sure],
                ps,
            )),
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![mark, not],
                ps,
            )),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                seq![(yes, value), (no, boxed)],
                ps,
            ) && match (none, o) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
    ensures
        fits ==> worth_any(w, r, at, may),
        !fits && none is Some ==> worth_any(w, r, at, just(Value::Str(Seq::empty()))),
        !fits && none is None ==> worth_any(w, r, at, just(Value::Missing)),
{
    lemma_conditions(w, mark, sure, not, yes, no, at, fits, untrue());
    let m = truth(
        Ok(
            if fits {
                Truth::True
            } else {
                Truth::False
            },
        ),
    );
    let (first, second) = (all_of(seq![m, untrue()]), all_of(seq![m, not_of(untrue())]));
    let any: Comes = |g: Fate<Value>| true;
    assert(worth_any(w, value, at, any)) by {
        reveal(comes);
    }
    let other: Option<Comes> = match none {
        Some(_) => Some(just(Value::Str(Seq::empty()))),
        None => None,
    };
    if let Some(n) = none {
        lemma_text_worth(w, n, at, Seq::empty());
        assert forall|x: means::Term| #[trigger] says_term(n.formal(), x) implies comes(
            w,
            x,
            at,
            just(Value::Str(Seq::empty())),
        ) by {
            lemma_gives_comes(w, x, at, Value::Str(Seq::empty()));
        }
    }
    let mays = seq![(first, any), (second, may)];
    let cases = seq![(yes, value), (no, boxed)];
    assert forall|j: int| 0 <= j < cases.len() implies may_be(
        w,
        (#[trigger] cases[j]).0,
        at,
        mays[j].0,
    ) && worth_any(w, cases[j].1, at, mays[j].1) by {}
    lemma_choose_worth_any(w, r, cases, none, at, mays, other);
    let out = chosen(mays, other);
    assert forall|a: Fate<Said>| #[trigger] first(a) implies a == Ok::<Said, Stop>(Said::False) by {
        let (b, c) = lemma_two(m, untrue(), a);
        lemma_all_values(b->Ok_0, c->Ok_0);
    }
    assert forall|a: Fate<Said>| #[trigger] second(a) implies a == Ok::<Said, Stop>(
        if fits {
            Said::True
        } else {
            Said::False
        },
    ) by {
        let (b, c) = lemma_two(m, not_of(untrue()), a);
        let h = choose|h: Fate<Said>| #[trigger] untrue()(h) && c == turned(h);
        lemma_all_values(b->Ok_0, c->Ok_0);
    }
    let goal: Comes = if fits {
        may
    } else if none is Some {
        just(Value::Str(Seq::empty()))
    } else {
        just(Value::Missing)
    };
    assert forall|g: Fate<Value>| #[trigger] out(g) implies goal(g) by {
        reveal_with_fuel(chooses, 3);
        let rest = mays.drop_first();
        assert(rest[0] == mays[1]);
        assert(rest.drop_first().len() == 0);
    }
    lemma_wider_worth_any(w, r, at, out, goal);
}

} // verus!

#[verus_verify]
impl Kql<'_> {
    /// A column: its value where the row has a match and is certain, a box where it has one
    /// and is not, and else `""` for a text and null for another type.
    #[expect(clippy::too_many_arguments, reason = "the parts of one column's term")]
    #[verus_spec(r =>
        requires
            plainly(got.formal()),
            no_constant(got.formal()),
        ensures
            forall|parts: Seq<Piece>, i: int|
                #[trigger] is_column(parts, i, ty, *text, got, *sure) ==> tells_given(
                    self.s.follows().says().rows, parts, i, *text, r),
            forall|parts: Seq<Piece>, i: int|
                #[trigger] is_boxed(parts, i, ty, *text, *sure) ==> boxes_column(parts, i, *text, r),
    )]
    fn column_taken(
        &self,
        stage: &Parse,
        scanned: &Written,
        text: &Term,
        got: Term,
        sure: &Predicate,
        name: &str,
        ty: Type,
    ) -> Term {
        proof_decl! { let ghost taken_here = got; }
        let mark = marked();
        let not = Predicate::not(sure.again());
        proof_decl! { let ghost (k0, n0) = (mark, not); }
        let (one, more) = (mark.again(), sure.again());
        proof_decl! { let ghost (m1, s1) = (one, more); }
        let yes = Predicate::all(vec![one, more]);
        let no = Predicate::all(vec![mark, not]);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(yes.formal(), p) implies (
            p matches means::Predicate::All(ps) && each_says(seq![k0, *sure], ps)) by {
                let ps = p->All_0;
                assert(says(seq![m1, s1][0].formal(), ps[0]));
                assert(says(seq![m1, s1][1].formal(), ps[1]));
                assert(seq![k0, *sure][0] == k0 && seq![k0, *sure][1] == *sure);
            }
        }
        let value = if ty.is(Type::Str) {
            got
        } else {
            self.read_as(got, ty)
        };
        let other = boxed(stage, scanned, text, Some(name));
        let none = if ty.is(Type::Str) {
            Some(Term::text(""))
        } else {
            None
        };
        proof_decl! { let ghost (y0, v0, w0, o0, e0) = (yes, value, no, other, none); }
        let cases = vec![(yes, value), (no, other)];
        proof! { assert(cases@ =~= seq![(y0, v0), (w0, o0)]); }
        let r = Term::choose(cases, none);
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert forall|parts: Seq<Piece>, i: int|
                #[trigger] is_column(parts, i, ty, *text, taken_here, *sure) implies tells_given(
                    self.s.follows().says().rows, parts, i, *text, r) by {
                lemma_typed_tells(self.s.follows().says().rows, parts, i, *text, taken_here, v0, k0,
                    *sure, n0, y0, w0, o0, e0, r);
            }
            assert forall|parts: Seq<Piece>, i: int|
                #[trigger] is_boxed(parts, i, ty, *text, *sure) implies boxes_column(parts, i, *text, r) by {
                lemma_boxed_column(parts, i, ty, *text, v0, k0, *sure, n0, y0, w0, o0, e0, r);
            }
        }
        r
    }

    /// The test of a text and the columns, of a typed pattern that is proved. A row is
    /// certain where its first match has only plain captures; any other row that has a
    /// match is a box.
    #[expect(
        clippy::too_many_lines,
        reason = "the two loops and their invariants stand together"
    )]
    #[expect(
        clippy::implicit_saturating_add,
        reason = "vstd does not say what `saturating_add` gives"
    )]
    #[verus_spec(r =>
        requires
            takes_typed(stage.parts@, stage.relaxed),
        ensures
            token_blind() && 0 < stage.parts@.len() < i64::MAX ==> tests_fit(stage.parts@, *text, r.0)
                && sets_given(self.s.follows().says().rows, r.1@, stage.parts@, *text)
                && guesses_nothing(stage.parts@, *text, (r.0, r.1@)),
    )]
    pub(super) fn typed_taken(
        &self,
        text: &Term,
        stage: &Parse,
    ) -> (Predicate, Vec<(String, Term)>) {
        let parts: &[Piece] = &stage.parts;
        if parts.is_empty() {
            // No such pattern has a typed column: nothing is claimed of it.
            return (marked(), Vec::new());
        }
        let scanned = writer(parts);
        let mut captures: Vec<Term> = Vec::new();
        let mut shapes: Vec<Predicate> = Vec::new();
        let mut i = 0;
        let mut n: i64 = 0;
        proof_decl! {
            let ghost good = token_blind() && 0 < parts@.len() < i64::MAX;
            let ghost whole = all_covered(parts@, false);
            let ghost mut cols = Seq::<int>::empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                parts@.len() > 0,
                scanned.is_of(parts@),
                takes_typed(parts@, false),
                good == (token_blind() && 0 < parts@.len() < i64::MAX),
                captures@.len() == named(parts@.take(i as int)).len(),
                captures@.len() <= i,
                n == captures@.len() || n == i64::MAX,
                good ==> n == captures@.len(),
                forall|k: int| 0 <= k < captures@.len() ==> plainly((#[trigger] captures@[k]).formal())
                    && no_constant(captures@[k].formal()),
                good ==> forall|k: int| 0 <= k < captures@.len() ==> takes_group(parts@, k, *text, #[trigger] captures@[k]),
                good ==> forall|j: int| 0 <= j < shapes@.len() ==> shape_fits(parts@, *text, #[trigger] shapes@[j]),
                good ==> all_guarded(parts@, *text, shapes@, cols),
                good ==> forall|c: int| 0 <= c < i && #[trigger] is_typed(parts@, c) ==> cols.contains(c),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            proof! { lemma_last_piece(parts@, i as int); }
            if let Piece::Column(_, ty, _) = &parts[i] {
                let ty = *ty;
                proof_decl! { let ghost cols_before = cols; }
                if n < i64::MAX {
                    n += 1;
                }
                let once = text.again();
                proof! { lemma_again(once, *text); }
                let got = group(&scanned, n, once);
                proof! {
                    assert(scanned.is_of(parts@));
                    if good {
                        assert(takes_group(parts@, captures@.len() as int, *text, got));
                    }
                }
                if !ty.is(Type::Str) {
                    let shape = plain_shape(ty);
                    let copy = got.again();
                    proof_decl! { let ghost twin = copy; }
                    let part = shaped(copy, shape);
                    proof! {
                        assert(parts@[i as int] is Column);
                        assert(is_typed(parts@, i as int));
                        if good {
                            assert forall|w: World, at: Scope, g: Fate<Value>| #[trigger]
                                worth_any(w, got, at, fate(g)) && (g matches Ok(v) ==> v is Str)
                                implies may_be(w, part, at, of_shape(shape_of(ty), g)) by {
                                assert(worth_any(w, twin, at, fate(g)));
                            }
                            lemma_shape_fits(parts@, i as int, *text, got, part);
                        }
                    }
                    proof_decl! { let ghost (had, old_cols) = (shapes@, cols); }
                    shapes.push(part);
                    proof! {
                        cols = cols.push(i as int);
                        if good {
                            assert(guards(parts@, *text, i as int, part)) by {
                                assert forall|w: World, at: Scope, v: Value|
                                    #[trigger] worth_any(w, *text, at, fate(Ok(v))) && v is Str implies may_be(
                                    w, part, at, of_shape(shape_of(ty), Ok(Value::Str(taken(
                                        parts@, named(parts@.take(i as int)).len() as int, meant(v)))))) by {
                                    let g = taken_of(parts@, captures@.len() as int, Ok(v));
                                    assert(worth_any(w, got, at, fate(g)));
                                    assert(worth_any(w, twin, at, fate(g)));
                                }
                            }
                            assert forall|j: int| 0 <= j < shapes@.len() implies is_typed(parts@, #[trigger] cols[j])
                                && guards(parts@, *text, cols[j], shapes@[j]) by {
                                if j < had.len() {
                                    assert(cols[j] == old_cols[j] && shapes@[j] == had[j]);
                                }
                            }
                        }
                    }
                }
                proof! {
                    if good {
                        assert forall|c: int| 0 <= c < i + 1 && #[trigger] is_typed(parts@, c) implies cols.contains(c) by {
                            if c == i {
                                assert(cols[cols.len() - 1] == c);
                            } else {
                                assert(cols_before.contains(c));
                                let j = choose|j: int| 0 <= j < cols_before.len() && cols_before[j] == c;
                                assert(cols[j] == c);
                            }
                        }
                    }
                }
                captures.push(got);
            }
            i += 1;
        }
        proof! { assert(parts@.take(i as int) =~= parts@); }
        let once = text.again();
        proof! { lemma_again(once, *text); }
        proof_decl! { let ghost sent = once; }
        let matched = crate::kql::parse::matches(&scanned, once);
        proof! {
            assert(scanned.is_of(parts@));
            assert(tests_fit(parts@, *text, matched));
            assert(reach_fits(parts@, sent, matched));
            assert(reach_fits(parts@, *text, matched)) by {
                assert forall|w: World, at: Scope, v: Value|
                    #[trigger] worth_any(w, *text, at, fate(Ok(v))) && v is Str && (exists|o: Seq<Text>|
                        #[trigger] reaches(scan_bits(parts@), is_closed(parts@), meant(v), 0, o))
                        implies may_be(w, matched, at, truth(Ok(crate::words::Truth::True))) by {
                    assert(worth_any(w, sent, at, fate(Ok(v))));
                }
            }
        }
        proof_decl! { let ghost parted = shapes@; }
        let sure = Predicate::all(shapes);
        let yes = Predicate::all(vec![matched.again(), sure.again()]);
        let lit_true = Predicate::literal(Truth::True);
        let lit_false = Predicate::literal(Truth::False);
        proof_decl! { let ghost (lt, lf) = (lit_true, lit_false); }
        let sound = Term::bool(lit_true);
        let unsound = Term::bool(lit_false);
        let other = boxed(stage, &scanned, text, None);
        proof_decl! { let ghost (y0, s0, o0, u0, m0) = (yes, sound, other, unsound, matched); }
        let cases = vec![(yes, sound), (matched, other)];
        proof! { assert(cases@ =~= seq![(y0, s0), (m0, o0)]); }
        let picked = Term::choose(cases, Some(unsound));
        proof_decl! { let ghost p0 = picked; }
        let fits = Predicate::truth(picked);
        proof! {
            if good {
                assert forall|relaxed: bool, w: World, at: Scope, f: Fate<Value>|
                    #[trigger] worth_any(w, *text, at, fate(f)) && (f matches Ok(v) ==> v is Str && is_sure(
                        parts@, meant(v))) && all_covered(parts@, relaxed)
                        implies may_be(w, fits, at, truth(#[trigger] fitting(parts@, relaxed, f))) by {
                    assert(!relaxed);
                    assert(tests_fit(parts@, *text, m0));
                    assert(may_be(w, m0, at, truth(fitting(parts@, false, f))));
                    lemma_all_sure(w, parts@, *text, parted, sure, at, f);
                    lemma_typed_fits(w, parts@, *text, at, f, m0, sure, y0, o0, s0, lt, u0, lf, p0, fits);
                }
            }
        }
        proof! {
            if good {
                assert(!all_plain(parts@));
                assert forall|c: int| #[trigger] is_typed(parts@, c) implies cols.contains(c) by {}
                assert forall|w: World, at: Scope, v: Value|
                    #[trigger] worth_any(w, *text, at, fate(Ok(v))) && v is Str && is_guessed(parts@, meant(v))
                        implies may_be(w, sure, at, untrue()) by {
                    lemma_none_sure(w, parts@, *text, parted, cols, sure, at, v);
                }
                assert(is_box(o0));
                assert forall|w: World, at: Scope, v: Value, may: Comes|
                    #![trigger worth_any(w, *text, at, fate(Ok(v))), worth_any(w, o0, at, may)]
                    worth_any(w, *text, at, fate(Ok(v))) && v is Str && is_guessed(parts@, meant(v))
                        && worth_any(w, o0, at, may) implies may_be(w, fits, at, told_truth(may)) by {
                    assert(reach_fits(parts@, *text, m0));
                    assert(may_be(w, sure, at, untrue()));
                    assert(may_be(w, m0, at, truth(Ok(Truth::True))));
                    lemma_boxed_test(w, at, may, m0, sure, y0, o0, s0, lt, u0, lf, p0, fits);
                }
                assert(boxes_test(parts@, *text, fits));
            }
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        let mut k = 0;
        proof_decl! { let ghost rows = self.s.follows().says().rows; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                parts@.len() > 0,
                scanned.is_of(parts@),
                takes_typed(parts@, false),
                good == (token_blind() && 0 < parts@.len() < i64::MAX),
                rows == self.s.follows().says().rows,
                k == set@.len(),
                k == named(parts@.take(i as int)).len(),
                k <= i,
                captures@.len() == named(parts@).len(),
                forall|k: int| 0 <= k < captures@.len() ==> plainly((#[trigger] captures@[k]).formal())
                    && no_constant(captures@[k].formal()),
                good ==> forall|k: int| 0 <= k < captures@.len() ==> takes_group(parts@, k, *text, #[trigger] captures@[k]),
                good ==> forall|j: int| 0 <= j < parted.len() ==> shape_fits(parts@, *text, #[trigger] parted[j]),
                forall|p: means::Predicate| #[trigger]
                    says(sure.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(parted, ps)),
                forall|j: int| 0 <= j < set@.len() ==> (#[trigger] set@[j]).0@ == named(parts@)[j],
                good ==> forall|j: int| 0 <= j < i && #[trigger] parts@[j] is Column ==> tells_given(
                    rows, parts@, j, *text, set@[named(parts@.take(j)).len() as int].1),
                good ==> false_where_guessed(parts@, *text, sure),
                good ==> forall|j: int| 0 <= j < i && #[trigger] parts@[j] is Column ==> boxes_column(
                    parts@, j, *text, set@[named(parts@.take(j)).len() as int].1),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            proof! {
                lemma_last_piece(parts@, i as int);
                lemma_prefix(parts@, i + 1);
                lemma_names_before(parts@, i as int);
            }
            proof_decl! { let ghost before = set@; }
            if let Piece::Column(name, ty, _) = &parts[i] {
                let ty = *ty;
                let got = captures[k].again();
                proof_decl! { let ghost (twin, was) = (got, captures@[k as int]); }
                let term = self.column_taken(stage, &scanned, text, got, &sure, name.as_str(), ty);
                proof! {
                    if good {
                        assert forall|w: World, at: Scope, f: Fate<Value>| #[trigger]
                            worth_any(w, *text, at, fate(f)) && (f matches Ok(v) ==> v is Str && is_sure(
                                parts@, meant(v))) && all_covered(parts@, false)
                                implies may_be(w, sure, at, sure_may(parts@, f)) by {
                            lemma_all_sure(w, parts@, *text, parted, sure, at, f);
                        }
                        assert(shape_fits(parts@, *text, sure));
                        assert(takes_group(parts@, k as int, *text, was));
                        assert(takes_group(parts@, k as int, *text, twin)) by {
                            assert forall|w: World, at: Scope, f: Fate<Value>| #[trigger]
                                worth_any(w, *text, at, fate(f)) && (f matches Ok(v) ==> v is Str)
                                implies worth_any(w, twin, at, fate(taken_of(parts@, k as int, f))) by {
                                assert(worth_any(w, was, at, fate(taken_of(parts@, k as int, f))));
                            }
                        }
                        assert(is_column(parts@, i as int, ty, *text, twin, sure));
                        assert(is_boxed(parts@, i as int, ty, *text, sure));
                    }
                }
                set.push((name.clone(), term));
                k += 1;
            }
            proof! {
                if parts@[i as int] is Column {
                    assert(set@.len() == before.len() + 1);
                    assert(set@.drop_last() =~= before);
                    assert(set@.last().0@ == named(parts@)[before.len() as int]);
                    assert(good ==> tells_given(rows, parts@, i as int, *text, set@.last().1));
                    assert(good ==> boxes_column(parts@, i as int, *text, set@.last().1));
                }
                lemma_one_more_set(rows, parts@, *text, before, set@, i as int, good);
            }
            i += 1;
        }
        proof! { assert(parts@.take(i as int) =~= parts@); }
        (fits, set)
    }
}
