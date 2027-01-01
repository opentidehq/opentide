//! `kvParse()`'s expression for a key, as `strings.rs` (`Pairs::new` with the defaults,
//! and `kv_value` for the last of a key) writes it: [`pattern`] is the text, and
//! [`lemma_reads`] says that `opentide_semantics::perl::read_perl` reads it into a tree
//! with the outcomes of [`super::kv_found::whole`].
//!
//! That the module builds this text is not proved: `kv_value` is not verified code.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    How, Place, State, Tree, captures, fresh, is_place, narrowest, outcomes, widest,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{
    Flags, Kept, Met, Quoted, agreed, alternatives, alternatives_is, at, keeping, may_repeat, part,
    read_perl, repeats_group, row as read_row, row_is, starts_flags, unquoted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{kv_key, kv_plain, kv_read};
#[cfg(verus_keep_ghost)]
use super::kv_classes::{
    blank, class, item, key_ends, lemma_fits, more_classes, plain_ends, value_classes, word_ends,
};
#[cfg(verus_keep_ghost)]
use super::kv_found::{a_key, holds_value, lemma_found, whole};
#[cfg(verus_keep_ghost)]
use super::kv_lean::{lean, lemma_lean};
#[cfg(verus_keep_ghost)]
use super::kv_named::last_of;
#[cfg(verus_keep_ghost)]
use super::kv_part::{literal, quoted_text};
#[cfg(verus_keep_ghost)]
use super::kv_reads::{
    after, all_sound, class_text, exactly, fl, has_at, jv, lemma_ahead, lemma_alternative,
    lemma_at, lemma_behind, lemma_char, lemma_class, lemma_cut, lemma_end, lemma_escaped,
    lemma_group, lemma_last_alternative, lemma_place, lemma_plain_group, lemma_repeat, lemma_step,
    lemma_unrepeated, meant, members, repetition, sound, spell, spelled,
};
#[cfg(verus_keep_ghost)]

verus! {

/// The members of `[\s,]`.
pub open spec fn space_ms() -> Seq<(bool, char)> {
    seq![(true, 's'), (false, ',')]
}

/// What the class of a word in `part` leaves out.
pub open spec fn word_ms() -> Seq<(bool, char)> {
    seq![(true, 's'), (false, ','), (false, '='), (false, '"'), (false, '\''), (true, '\\')]
}

/// What the class of a key without quotes leaves out.
pub open spec fn key_ms() -> Seq<(bool, char)> {
    seq![
        (true, 's'),
        (false, ','),
        (false, '='),
        (false, '"'),
        (false, '\''),
        (true, '\\'),
        (false, '('),
        (false, ')'),
        (true, '['),
        (true, ']'),
        (false, '{'),
        (false, '}'),
        (false, '<'),
        (false, '>'),
        (false, ';'),
        (false, '|'),
        (false, '&'),
    ]
}

/// What the class of a value without quotes leaves out.
pub open spec fn plain_ms() -> Seq<(bool, char)> {
    seq![
        (true, 's'),
        (false, ','),
        (false, '='),
        (false, '"'),
        (false, '\''),
        (true, '\\'),
        (false, '('),
        (false, ')'),
        (true, '['),
        (true, ']'),
        (false, '{'),
        (false, '}'),
        (false, '<'),
        (false, '>'),
        (false, ';'),
        (false, '&'),
    ]
}

/// `"\\=` and `'\\=`.
pub open spec fn name_ms(quote: char) -> Seq<(bool, char)> {
    seq![(false, quote), (true, '\\'), (false, '=')]
}

/// What a quoted value inside `part` leaves out: its quote and `\`.
pub open spec fn in_ms(quote: char) -> Seq<(bool, char)> {
    seq![(false, quote), (true, '\\')]
}

/// What the quoted value that is taken leaves out: its quote only.
pub open spec fn not_ms(quote: char) -> Seq<(bool, char)> {
    seq![(false, quote)]
}

/// `.:!?`, which a value without quotes may not end with.
pub open spec fn mark_ms() -> Seq<(bool, char)> {
    seq![(false, '.'), (false, ':'), (false, '!'), (false, '?')]
}

/// `[^…]+`.
pub open spec fn many_text(ms: Seq<(bool, char)>) -> Text {
    class_text(true, ms) + seq!['+']
}

/// `q[^…]+q`, with `sign` the `+` or `*`.
pub open spec fn between_text(q: char, ms: Seq<(bool, char)>, sign: char) -> Text {
    seq![q] + (class_text(true, ms) + (seq![sign] + seq![q]))
}

/// `plain+(?:=plain+)*(?<![.:!?])`.
pub open spec fn raw_text() -> Text {
    many_text(plain_ms()) + (seq!['(', '?', ':'] + (seq!['='] + (many_text(plain_ms()) + (seq![')']
        + (seq!['*'] + (seq!['(', '?', '<', '!'] + (class_text(false, mark_ms()) + seq![')'])))))))
}

/// `(?: = |=)`.
pub open spec fn sign_text() -> Text {
    seq!['(', '?', ':'] + (seq![' '] + (seq!['='] + (seq![' '] + (seq!['|'] + (seq!['='] + seq![
        ')',
    ])))))
}

/// `(?:"[^"\\]*"|'[^'\\]*'|raw)`.
pub open spec fn given_text() -> Text {
    seq!['(', '?', ':'] + (between_text('"', in_ms('"'), '*') + (seq!['|'] + (between_text(
        '\'',
        in_ms('\''),
        '*',
    ) + (seq!['|'] + (raw_text() + seq![')'])))))
}

/// `KEY`.
pub open spec fn keys_text() -> Text {
    seq!['(', '?', ':'] + (between_text('"', name_ms('"'), '+') + (seq!['|'] + (between_text(
        '\'',
        name_ms('\''),
        '+',
    ) + (seq!['|'] + (many_text(key_ms()) + seq![')'])))))
}

/// `(?:(?: = |=)value)`, what makes a key in `part` a pair.
pub open spec fn pair_text() -> Text {
    seq!['(', '?', ':'] + (sign_text() + (given_text() + seq![')']))
}

/// `part`: a key with its sign and value, or a word.
pub open spec fn part_text() -> Text {
    seq!['(', '?', ':'] + (keys_text() + (pair_text() + (seq!['|'] + (many_text(word_ms()) + seq![
        ')',
    ]))))
}

/// `(?:part[\s,]+)*`.
pub open spec fn skip_text() -> Text {
    seq!['(', '?', ':'] + (part_text() + (class_text(false, space_ms()) + (seq!['+'] + (seq![')']
        + seq!['*']))))
}

/// `(?<! = )`.
pub open spec fn behind_text() -> Text {
    seq!['(', '?', '<', '!'] + (seq![' '] + (seq!['='] + (seq![' '] + seq![')'])))
}

/// A key as `strings.rs` (`literal`) writes it: `\` before `_` and `.`.
pub open spec fn escaped(t: Text) -> Text
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        (if t[0] == '_' || t[0] == '.' {
            seq!['\\', t[0]]
        } else {
            seq![t[0]]
        }) + escaped(t.skip(1))
    }
}

/// The key, which `literal` leaves as it is between the quotes that follow.
pub open spec fn quoted_key(q: char, name: Text) -> Text {
    seq![q] + escaped(name) + seq![q]
}

/// `(?:k|"k"|'k')`, the key that is looked for in its three forms.
pub open spec fn names_text(name: Text) -> Text {
    seq!['(', '?', ':'] + (escaped(name) + (seq!['|'] + (quoted_key('"', name) + (seq!['|'] + (
    quoted_key('\'', name) + seq![')'])))))
}

/// `"([^"]*)"`.
pub open spec fn quoted_alt_text(q: char) -> Text {
    seq![q] + (seq!['('] + (class_text(true, not_ms(q)) + (seq!['*'] + (seq![')'] + seq![q]))))
}

/// The sign behind the key, the value in one of three groups, and `(?=[\s,]|$)`.
pub open spec fn value_text() -> Text {
    seq!['(', '?', ':'] + (sign_text() + (seq!['(', '?', ':'] + (quoted_alt_text('"') + (seq!['|']
        + (quoted_alt_text('\'') + (seq!['|'] + (seq!['('] + (raw_text() + (seq![')'] + (seq![')']
        + (seq!['(', '?', '='] + (class_text(false, space_ms()) + (seq!['|'] + (seq!['$'] + (seq![
        ')',
    ] + seq![')'])))))))))))))))
}

/// The whole expression.
pub open spec fn pattern(name: Text) -> Text {
    seq!['(', '?', 's', ')'] + (seq!['^'] + (class_text(false, space_ms()) + (seq!['*'] + (
    skip_text() + (behind_text() + (names_text(name) + value_text()))))))
}

/// A set of a class without `^`.
pub open spec fn one_of(ms: Seq<(bool, char)>, negated: bool) -> Tree {
    Tree::One(members(ms), negated)
}

/// The tree of `a` and then `b`.
pub open spec fn row(a: Tree, b: Tree) -> Tree {
    Tree::Row(Box::new(a), Box::new(b))
}

/// The tree of `a|b`.
pub open spec fn either(a: Tree, b: Tree) -> Tree {
    Tree::Either(Box::new(a), Box::new(b))
}

/// A row of one item, as `read_perl` ends each row.
pub open spec fn single(a: Tree) -> Tree {
    row(a, Tree::Empty)
}

/// `q[^…]q`, the class `least` or more times.
pub open spec fn between_tree(q: char, ms: Seq<(bool, char)>, least: nat) -> Tree {
    row(exactly(q), row(repetition(one_of(ms, true), least), single(exactly(q))))
}

/// The tree of [`raw_text`], a value without quotes.
pub open spec fn raw_tree() -> Tree {
    row(
        repetition(one_of(plain_ms(), true), 1),
        row(
            repetition(row(exactly('='), single(repetition(one_of(plain_ms(), true), 1))), 0),
            single(Tree::Behind(Box::new(single(one_of(mark_ms(), false))), true, 1, 1)),
        ),
    )
}

/// The tree of `(?: = |=)`.
pub open spec fn sign_tree() -> Tree {
    either(row(exactly(' '), row(exactly('='), single(exactly(' ')))), single(exactly('=')))
}

/// The tree of a value inside `part`, quoted or not.
pub open spec fn given_tree() -> Tree {
    either(between_tree('"', in_ms('"'), 0), either(between_tree('\'', in_ms('\''), 0), raw_tree()))
}

/// The tree of `KEY`: a key in double quotes, in single quotes or without.
pub open spec fn keys_tree() -> Tree {
    either(
        between_tree('"', name_ms('"'), 1),
        either(between_tree('\'', name_ms('\''), 1), single(repetition(one_of(key_ms(), true), 1))),
    )
}

/// The tree of `part`: a pair, or a word.
pub open spec fn part_tree() -> Tree {
    either(
        row(keys_tree(), single(row(sign_tree(), single(given_tree())))),
        single(repetition(one_of(word_ms(), true), 1)),
    )
}

/// The tree of `(?:part[\s,]+)*`, which passes what stands before a pair.
pub open spec fn skip_tree() -> Tree {
    repetition(row(part_tree(), single(repetition(one_of(space_ms(), false), 1))), 0)
}

/// The tree of `(?<! = )`.
pub open spec fn behind_tree() -> Tree {
    Tree::Behind(Box::new(row(exactly(' '), row(exactly('='), single(exactly(' '))))), true, 3, 3)
}

/// The tree of the key that is looked for: bare, in `"` or in `'`.
pub open spec fn names_tree(name: Text) -> Tree {
    either(
        literal(more_classes(), name),
        either(
            literal(more_classes(), quoted_text('"', name)),
            literal(more_classes(), quoted_text('\'', name)),
        ),
    )
}

/// `q([^q]*)q`, a quoted value held in the group `number`.
pub open spec fn quoted_alt_tree(q: char, number: nat) -> Tree {
    row(
        exactly(q),
        row(
            Tree::Group(Some(number), Box::new(single(repetition(one_of(not_ms(q), true), 0)))),
            single(exactly(q)),
        ),
    )
}

/// The tree of `(?=[\s,]|$)`, which stands behind the value.
pub open spec fn ahead_tree() -> Tree {
    Tree::Ahead(
        Box::new(either(single(one_of(space_ms(), false)), single(Tree::At(Place::LastLineEnd)))),
        false,
    )
}

/// The tree of the sign, the value in groups 1 to 3 and what must follow it.
pub open spec fn value_tree() -> Tree {
    row(
        sign_tree(),
        row(
            either(
                quoted_alt_tree('"', 1),
                either(
                    quoted_alt_tree('\'', 2),
                    single(Tree::Group(Some(3nat), Box::new(raw_tree()))),
                ),
            ),
            single(ahead_tree()),
        ),
    )
}

/// What `read_perl` makes of the expression.
pub open spec fn tree(name: Text) -> Tree {
    row(
        Tree::At(Place::Start),
        row(
            repetition(one_of(space_ms(), false), 0),
            row(skip_tree(), row(behind_tree(), row(names_tree(name), single(value_tree())))),
        ),
    )
}

pub(super) proof fn lemma_sound(ms: Seq<(bool, char)>)
    requires
        forall|i: int| 0 <= i < ms.len() ==> sound(#[trigger] ms[i]),
        forall|i: int|
            0 <= i < ms.len() - 1 && #[trigger] ms[i] == (false, '&') ==> ms[i + 1] != (false, '&'),
    ensures
        all_sound(ms),
    decreases ms.len(),
{
    if ms.len() > 0 {
        assert(sound(ms[0]));
        let more = ms.skip(1);
        assert forall|i: int| 0 <= i < more.len() implies sound(#[trigger] more[i]) by {
            assert(more[i] == ms[i + 1]);
        }
        assert forall|i: int|
            0 <= i < more.len() - 1 && #[trigger] more[i] == (false, '&') implies more[i + 1] != (
            false,
            '&',
        ) by {
            assert(more[i] == ms[i + 1]);
            assert(more[i + 1] == ms[i + 2]);
        }
        lemma_sound(more);
    }
}

/// A place behind which a row ends.
pub open spec fn ends(q: Quoted, k: nat) -> bool {
    at(q, k) == Some(')') || at(q, k) == Some('|')
}

/// `[^…]+` as a row.
proof fn lemma_many(q: Quoted, i: nat, ms: Seq<(bool, char)>, met: Met, first: bool)
    requires
        has_at(q, i, many_text(ms)),
        all_sound(ms),
        ms.len() > 0,
        ends(q, i + many_text(ms).len()),
    ensures
        read_row(jv(), q, i, fl(), met, first) == Some(
            (single(repetition(one_of(ms, true), 1)), i + many_text(ms).len(), fl(), met),
        ),
{
    let c = class_text(true, ms);
    lemma_cut(q, i, c, seq!['+']);
    lemma_class(q, i, true, ms, met);
    let k = i + c.len();
    lemma_at(q, k, seq!['+'], 0);
    lemma_repeat(q, k, one_of(ms, true), 1);
    lemma_end(q, k + 1, met, false);
    lemma_step(
        q,
        i,
        met,
        first,
        one_of(ms, true),
        k,
        met,
        repetition(one_of(ms, true), 1),
        k + 1,
        Tree::Empty,
        k + 1,
        met,
    );
}

/// A character that ends its row.
proof fn lemma_one_char(q: Quoted, i: nat, c: char, met: Met, first: bool)
    requires
        has_at(q, i, seq![c]),
        c == '=' || c == ' ' || c == '"' || c == '\'',
        ends(q, i + 1),
    ensures
        read_row(jv(), q, i, fl(), met, first) == Some((single(exactly(c)), i + 1, fl(), met)),
{
    lemma_char(q, i, c, met);
    lemma_unrepeated(q, i + 1, exactly(c));
    lemma_end(q, i + 1, met, false);
    lemma_step(
        q,
        i,
        met,
        first,
        exactly(c),
        i + 1,
        met,
        exactly(c),
        i + 1,
        Tree::Empty,
        i + 1,
        met,
    );
}

/// A character before what is not a repetition of it.
proof fn lemma_then(
    q: Quoted,
    i: nat,
    c: char,
    met: Met,
    first: bool,
    rest: Tree,
    e: nat,
    met2: Met,
)
    requires
        has_at(q, i, seq![c]),
        c == '=' || c == ' ' || c == '"' || c == '\'',
        at(q, i + 1) matches Some(d) && super::kv_reads::calm(d),
        i + 1 <= q.len(),
        read_row(jv(), q, i + 1, fl(), met, false) == Some((rest, e, fl(), met2)),
    ensures
        read_row(jv(), q, i, fl(), met, first) == Some((row(exactly(c), rest), e, fl(), met2)),
{
    lemma_char(q, i, c, met);
    lemma_unrepeated(q, i + 1, exactly(c));
    lemma_step(q, i, met, first, exactly(c), i + 1, met, exactly(c), i + 1, rest, e, met2);
}

proof fn lemma_between(
    q: Quoted,
    i: nat,
    c: char,
    ms: Seq<(bool, char)>,
    least: nat,
    met: Met,
    first: bool,
)
    requires
        has_at(
            q,
            i,
            between_text(
                c,
                ms,
                if least == 1 {
                    '+'
                } else {
                    '*'
                },
            ),
        ),
        c == '"' || c == '\'',
        least <= 1,
        all_sound(ms),
        ms.len() > 0,
        ends(q, i + between_text(c, ms, '+').len()),
    ensures
        read_row(jv(), q, i, fl(), met, first) == Some(
            (between_tree(c, ms, least), i + between_text(c, ms, '+').len(), fl(), met),
        ),
{
    let sym = if least == 1 {
        '+'
    } else {
        '*'
    };
    let cl = class_text(true, ms);
    let n = cl.len();
    lemma_cut(q, i, seq![c], cl + (seq![sym] + seq![c]));
    lemma_cut(q, i + 1, cl, seq![sym] + seq![c]);
    let k = i + 1 + n;
    lemma_cut(q, k, seq![sym], seq![c]);
    lemma_class(q, i + 1, true, ms, met);
    lemma_at(q, k, seq![sym], 0);
    lemma_at(q, k + 1, seq![c], 0);
    lemma_one_char(q, k + 1, c, met, false);
    lemma_repeat(q, k, one_of(ms, true), least);
    let rest = single(exactly(c));
    lemma_step(
        q,
        i + 1,
        met,
        false,
        one_of(ms, true),
        k,
        met,
        repetition(one_of(ms, true), least),
        k + 1,
        rest,
        k + 2,
        met,
    );
    lemma_then(q, i, c, met, first, row(repetition(one_of(ms, true), least), rest), k + 2, met);
}

proof fn lemma_raw(q: Quoted, i: nat, met: Met, first: bool)
    requires
        has_at(q, i, raw_text()),
        ends(q, i + raw_text().len()),
    ensures
        read_row(jv(), q, i, fl(), met, first) == Some(
            (raw_tree(), i + raw_text().len(), fl(), met),
        ),
        at(q, i) == Some('['),
{
    let pm = plain_ms();
    let mm = mark_ms();
    lemma_sound(pm);
    lemma_sound(mm);
    let many = many_text(pm);
    let cm = class_text(false, mm);
    let n = many.len();
    let t6 = cm + seq![')'];
    let t5 = seq!['(', '?', '<', '!'] + t6;
    let t4 = seq!['*'] + t5;
    let t3 = seq![')'] + t4;
    let t2 = many + t3;
    let t1 = seq!['='] + t2;
    let t0 = seq!['(', '?', ':'] + t1;
    let b = i + n;
    let c = b + 3;
    let d = c + 1;
    let e = d + n;
    let f = e + 1;
    let g = f + 1;
    let h = g + 4;
    let m = h + cm.len();
    lemma_cut(q, i, many, t0);
    lemma_cut(q, b, seq!['(', '?', ':'], t1);
    lemma_cut(q, c, seq!['='], t2);
    lemma_cut(q, d, many, t3);
    lemma_cut(q, e, seq![')'], t4);
    lemma_cut(q, f, seq!['*'], t5);
    lemma_cut(q, g, seq!['(', '?', '<', '!'], t6);
    lemma_cut(q, h, cm, seq![')']);
    lemma_at(q, e, seq![')'], 0);
    lemma_at(q, f, seq!['*'], 0);
    lemma_at(q, g, seq!['(', '?', '<', '!'], 0);
    lemma_at(q, m, seq![')'], 0);
    assert(i + raw_text().len() == m + 1);
    // `(?<![.:!?])`.
    let marks = one_of(mm, false);
    lemma_class(q, h, false, mm, met);
    lemma_unrepeated(q, m, marks);
    lemma_end(q, m, met, false);
    lemma_step(q, h, met, true, marks, m, met, marks, m, Tree::Empty, m, met);
    lemma_last_alternative(q, h, met, single(marks), m, met);
    assert(widest(Tree::Empty) == Some(0nat) && narrowest(Tree::Empty) == 0);
    assert(widest(marks) == Some(1nat) && narrowest(marks) == 1);
    assert(widest(single(marks)) == Some(1nat) && narrowest(single(marks)) == 1);
    lemma_behind(q, g, met, single(marks), m, met, 1);
    let behind = Tree::Behind(Box::new(single(marks)), true, 1, 1);
    lemma_unrepeated(q, m + 1, behind);
    lemma_end(q, m + 1, met, false);
    lemma_step(q, g, met, false, behind, m + 1, met, behind, m + 1, Tree::Empty, m + 1, met);
    // `(?:=plain+)*`.
    let again = repetition(one_of(pm, true), 1);
    lemma_many(q, d, pm, met, false);
    lemma_cut(q, d, class_text(true, pm), seq!['+']);
    lemma_class(q, d, true, pm, met);
    lemma_then(q, c, '=', met, true, single(again), e, met);
    let more = row(exactly('='), single(again));
    lemma_last_alternative(q, c, met, more, e, met);
    lemma_plain_group(q, b, met, more, e, met);
    lemma_repeat(q, f, more, 0);
    lemma_step(q, b, met, false, more, f, met, repetition(more, 0), g, single(behind), m + 1, met);
    // `plain+`.
    let one = one_of(pm, true);
    lemma_cut(q, i, class_text(true, pm), seq!['+']);
    lemma_class(q, i, true, pm, met);
    let k = i + class_text(true, pm).len();
    lemma_at(q, k, seq!['+'], 0);
    lemma_repeat(q, k, one, 1);
    lemma_step(
        q,
        i,
        met,
        first,
        one,
        k,
        met,
        repetition(one, 1),
        b,
        row(repetition(more, 0), single(behind)),
        m + 1,
        met,
    );
}

/// `(?: = |=)`.
proof fn lemma_sign_part(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, sign_text()),
    ensures
        part(jv(), q, i, fl(), met) == Some((sign_tree(), i + sign_text().len(), met)),
        i + sign_text().len() <= q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    let t5 = seq!['='] + seq![')'];
    let t4 = seq!['|'] + t5;
    let t3 = seq![' '] + t4;
    let t2 = seq!['='] + t3;
    let t1 = seq![' '] + t2;
    let j = i + 3;
    lemma_cut(q, i, seq!['(', '?', ':'], t1);
    lemma_cut(q, j, seq![' '], t2);
    lemma_cut(q, j + 1, seq!['='], t3);
    lemma_cut(q, j + 2, seq![' '], t4);
    lemma_cut(q, j + 3, seq!['|'], t5);
    lemma_cut(q, j + 4, seq!['='], seq![')']);
    lemma_at(q, j, seq![' '], 0);
    lemma_at(q, j + 1, seq!['='], 0);
    lemma_at(q, j + 2, seq![' '], 0);
    lemma_at(q, j + 3, seq!['|'], 0);
    lemma_at(q, j + 4, seq!['='], 0);
    lemma_at(q, j + 5, seq![')'], 0);
    lemma_one_char(q, j + 4, '=', met, true);
    lemma_last_alternative(q, j + 4, met, single(exactly('=')), j + 5, met);
    lemma_one_char(q, j + 2, ' ', met, false);
    lemma_then(q, j + 1, '=', met, false, single(exactly(' ')), j + 3, met);
    let tail = row(exactly('='), single(exactly(' ')));
    lemma_then(q, j, ' ', met, true, tail, j + 3, met);
    lemma_alternative(
        q,
        j,
        met,
        row(exactly(' '), tail),
        j + 3,
        met,
        single(exactly('=')),
        j + 5,
        met,
    );
    lemma_plain_group(q, i, met, sign_tree(), j + 5, met);
}

/// `(?:"[^"\\]*"|'[^'\\]*'|raw)`.
proof fn lemma_given_part(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, given_text()),
    ensures
        part(jv(), q, i, fl(), met) == Some((given_tree(), i + given_text().len(), met)),
        i + given_text().len() <= q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    lemma_sound(in_ms('"'));
    lemma_sound(in_ms('\''));
    let b1 = between_text('"', in_ms('"'), '*');
    let b2 = between_text('\'', in_ms('\''), '*');
    let t4 = raw_text() + seq![')'];
    let t3 = seq!['|'] + t4;
    let t2 = b2 + t3;
    let t1 = seq!['|'] + t2;
    let t0 = b1 + t1;
    let j = i + 3;
    let a = j + b1.len();
    let b = a + 1 + b2.len();
    let e = b + 1 + raw_text().len();
    lemma_cut(q, i, seq!['(', '?', ':'], t0);
    lemma_cut(q, j, b1, t1);
    lemma_cut(q, a, seq!['|'], t2);
    lemma_cut(q, a + 1, b2, t3);
    lemma_cut(q, b, seq!['|'], t4);
    lemma_cut(q, b + 1, raw_text(), seq![')']);
    lemma_at(q, a, seq!['|'], 0);
    lemma_at(q, b, seq!['|'], 0);
    lemma_at(q, e, seq![')'], 0);
    assert(between_text('"', in_ms('"'), '+').len() == b1.len());
    assert(between_text('\'', in_ms('\''), '+').len() == b2.len());
    lemma_raw(q, b + 1, met, true);
    lemma_last_alternative(q, b + 1, met, raw_tree(), e, met);
    lemma_between(q, a + 1, '\'', in_ms('\''), 0, met, true);
    lemma_alternative(
        q,
        a + 1,
        met,
        between_tree('\'', in_ms('\''), 0),
        b,
        met,
        raw_tree(),
        e,
        met,
    );
    lemma_between(q, j, '"', in_ms('"'), 0, met, true);
    lemma_alternative(
        q,
        j,
        met,
        between_tree('"', in_ms('"'), 0),
        a,
        met,
        either(between_tree('\'', in_ms('\''), 0), raw_tree()),
        e,
        met,
    );
    lemma_plain_group(q, i, met, given_tree(), e, met);
}

/// `KEY`.
proof fn lemma_keys_part(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, keys_text()),
    ensures
        part(jv(), q, i, fl(), met) == Some((keys_tree(), i + keys_text().len(), met)),
        i + keys_text().len() <= q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    lemma_sound(name_ms('"'));
    lemma_sound(name_ms('\''));
    lemma_sound(key_ms());
    let b1 = between_text('"', name_ms('"'), '+');
    let b2 = between_text('\'', name_ms('\''), '+');
    let km = many_text(key_ms());
    let t4 = km + seq![')'];
    let t3 = seq!['|'] + t4;
    let t2 = b2 + t3;
    let t1 = seq!['|'] + t2;
    let t0 = b1 + t1;
    let j = i + 3;
    let a = j + b1.len();
    let b = a + 1 + b2.len();
    let e = b + 1 + km.len();
    lemma_cut(q, i, seq!['(', '?', ':'], t0);
    lemma_cut(q, j, b1, t1);
    lemma_cut(q, a, seq!['|'], t2);
    lemma_cut(q, a + 1, b2, t3);
    lemma_cut(q, b, seq!['|'], t4);
    lemma_cut(q, b + 1, km, seq![')']);
    lemma_at(q, a, seq!['|'], 0);
    lemma_at(q, b, seq!['|'], 0);
    lemma_at(q, e, seq![')'], 0);
    let keys = single(repetition(one_of(key_ms(), true), 1));
    lemma_many(q, b + 1, key_ms(), met, true);
    lemma_last_alternative(q, b + 1, met, keys, e, met);
    lemma_between(q, a + 1, '\'', name_ms('\''), 1, met, true);
    lemma_alternative(q, a + 1, met, between_tree('\'', name_ms('\''), 1), b, met, keys, e, met);
    lemma_between(q, j, '"', name_ms('"'), 1, met, true);
    lemma_alternative(
        q,
        j,
        met,
        between_tree('"', name_ms('"'), 1),
        a,
        met,
        either(between_tree('\'', name_ms('\''), 1), keys),
        e,
        met,
    );
    lemma_plain_group(q, i, met, keys_tree(), e, met);
}

/// One part of a text: a pair or a word.
pub(super) proof fn lemma_part_part(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, part_text()),
    ensures
        part(jv(), q, i, fl(), met) == Some((part_tree(), i + part_text().len(), met)),
        i + part_text().len() <= q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    hide(keys_text);
    hide(given_text);
    hide(sign_text);
    hide(many_text);
    hide(keys_tree);
    hide(given_tree);
    hide(sign_tree);
    lemma_sound(word_ms());
    let wm = many_text(word_ms());
    let t2 = wm + seq![')'];
    let t1 = seq!['|'] + t2;
    let t0 = pair_text() + t1;
    let j = i + 3;
    let p = j + keys_text().len();
    let a = p + pair_text().len();
    let e = a + 1 + wm.len();
    lemma_cut(q, i, seq!['(', '?', ':'], keys_text() + t0);
    lemma_cut(q, j, keys_text(), t0);
    lemma_cut(q, p, pair_text(), t1);
    lemma_cut(q, a, seq!['|'], t2);
    lemma_cut(q, a + 1, wm, seq![')']);
    lemma_at(q, a, seq!['|'], 0);
    lemma_at(q, e, seq![')'], 0);
    // `(?:sign given)`.
    let s = p + 3;
    let g = s + sign_text().len();
    let close = g + given_text().len();
    lemma_cut(q, p, seq!['(', '?', ':'], sign_text() + (given_text() + seq![')']));
    lemma_cut(q, s, sign_text(), given_text() + seq![')']);
    lemma_cut(q, g, given_text(), seq![')']);
    lemma_at(q, close, seq![')'], 0);
    lemma_given_part(q, g, met);
    lemma_unrepeated(q, close, given_tree());
    lemma_end(q, close, met, false);
    lemma_step(
        q,
        g,
        met,
        false,
        given_tree(),
        close,
        met,
        given_tree(),
        close,
        Tree::Empty,
        close,
        met,
    );
    lemma_sign_part(q, s, met);
    lemma_unrepeated(q, g, sign_tree());
    let pair = row(sign_tree(), single(given_tree()));
    lemma_step(
        q,
        s,
        met,
        true,
        sign_tree(),
        g,
        met,
        sign_tree(),
        g,
        single(given_tree()),
        close,
        met,
    );
    lemma_last_alternative(q, s, met, pair, close, met);
    lemma_plain_group(q, p, met, pair, close, met);
    lemma_unrepeated(q, a, pair);
    lemma_end(q, a, met, false);
    lemma_step(q, p, met, false, pair, a, met, pair, a, Tree::Empty, a, met);
    lemma_keys_part(q, j, met);
    lemma_unrepeated(q, p, keys_tree());
    lemma_step(q, j, met, true, keys_tree(), p, met, keys_tree(), p, single(pair), a, met);
    let word = single(repetition(one_of(word_ms(), true), 1));
    lemma_many(q, a + 1, word_ms(), met, true);
    lemma_last_alternative(q, a + 1, met, word, e, met);
    lemma_alternative(q, j, met, row(keys_tree(), single(pair)), a, met, word, e, met);
    lemma_plain_group(q, i, met, part_tree(), e, met);
}

/// `(?:part[\s,]+)`, before its `*`.
proof fn lemma_skip_part(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, skip_text()),
    ensures
        part(jv(), q, i, fl(), met) == Some(
            (
                row(part_tree(), single(repetition(one_of(space_ms(), false), 1))),
                (i + skip_text().len() - 1) as nat,
                met,
            ),
        ),
        i + skip_text().len() <= q.len(),
        at(q, i) == Some('('),
        at(q, (i + skip_text().len() - 1) as nat) == Some('*'),
        !starts_flags(q, i),
{
    hide(part_text);
    hide(class_text);
    hide(part_tree);
    lemma_sound(space_ms());
    let cs = class_text(false, space_ms());
    let t3 = seq![')'] + seq!['*'];
    let t2 = seq!['+'] + t3;
    let t1 = cs + t2;
    let t0 = part_text() + t1;
    let j = i + 3;
    let c = j + part_text().len();
    let k = c + cs.len();
    lemma_cut(q, i, seq!['(', '?', ':'], t0);
    lemma_cut(q, j, part_text(), t1);
    lemma_cut(q, c, cs, t2);
    lemma_cut(q, k, seq!['+'], t3);
    lemma_cut(q, k + 1, seq![')'], seq!['*']);
    lemma_at(q, k, seq!['+'], 0);
    lemma_at(q, k + 1, seq![')'], 0);
    lemma_at(q, k + 2, seq!['*'], 0);
    let spaces = one_of(space_ms(), false);
    lemma_class(q, c, false, space_ms(), met);
    lemma_repeat(q, k, spaces, 1);
    lemma_end(q, k + 1, met, false);
    let seps = repetition(spaces, 1);
    lemma_step(q, c, met, false, spaces, k, met, seps, k + 1, Tree::Empty, k + 1, met);
    lemma_part_part(q, j, met);
    lemma_unrepeated(q, c, part_tree());
    lemma_step(q, j, met, true, part_tree(), c, met, part_tree(), c, single(seps), k + 1, met);
    let inner = row(part_tree(), single(seps));
    lemma_last_alternative(q, j, met, inner, k + 1, met);
    lemma_plain_group(q, i, met, inner, k + 1, met);
}

/// `(?<! = )`.
proof fn lemma_behind_part(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, behind_text()),
    ensures
        part(jv(), q, i, fl(), met) == Some((behind_tree(), i + behind_text().len(), met)),
        i + behind_text().len() <= q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    let t3 = seq![' '] + seq![')'];
    let t2 = seq!['='] + t3;
    let t1 = seq![' '] + t2;
    let j = i + 4;
    lemma_cut(q, i, seq!['(', '?', '<', '!'], t1);
    lemma_cut(q, j, seq![' '], t2);
    lemma_cut(q, j + 1, seq!['='], t3);
    lemma_cut(q, j + 2, seq![' '], seq![')']);
    lemma_at(q, j, seq![' '], 0);
    lemma_at(q, j + 1, seq!['='], 0);
    lemma_at(q, j + 2, seq![' '], 0);
    lemma_at(q, j + 3, seq![')'], 0);
    lemma_one_char(q, j + 2, ' ', met, false);
    lemma_then(q, j + 1, '=', met, false, single(exactly(' ')), j + 3, met);
    let tail = row(exactly('='), single(exactly(' ')));
    lemma_then(q, j, ' ', met, true, tail, j + 3, met);
    let t = row(exactly(' '), tail);
    lemma_last_alternative(q, j, met, t, j + 3, met);
    let sp = exactly(' ');
    let eq = exactly('=');
    assert(widest(Tree::Empty) == Some(0nat) && narrowest(Tree::Empty) == 0);
    assert(widest(sp) == Some(1nat) && narrowest(sp) == 1);
    assert(widest(eq) == Some(1nat) && narrowest(eq) == 1);
    assert(widest(single(sp)) == Some(1nat) && narrowest(single(sp)) == 1);
    assert(widest(tail) == Some(2nat) && narrowest(tail) == 2);
    assert(widest(t) == Some(3nat) && narrowest(t) == 3);
    lemma_behind(q, i, met, t, j + 3, met, 3);
}

/// A key, plain or between quotes.
proof fn lemma_literal(q: Quoted, i: nat, t: Text, met: Met, first: bool)
    requires
        has_at(q, i, escaped(t)),
        forall|k: int| 0 <= k < t.len() ==> kv_key(#[trigger] t[k]) || t[k] == '"' || t[k] == '\'',
        ends(q, i + escaped(t).len()),
    ensures
        read_row(jv(), q, i, fl(), met, first) == Some(
            (literal(more_classes(), t), i + escaped(t).len(), fl(), met),
        ),
    decreases t.len(),
{
    if t.len() == 0 {
        lemma_end(q, i, met, first);
    } else {
        let c = t[0];
        let more = t.skip(1);
        assert(kv_key(c) || c == '"' || c == '\'');
        let head = if c == '_' || c == '.' {
            seq!['\\', c]
        } else {
            seq![c]
        };
        lemma_cut(q, i, head, escaped(more));
        let j = i + head.len();
        assert forall|k: int| 0 <= k < more.len() implies kv_key(#[trigger] more[k]) || more[k]
            == '"' || more[k] == '\'' by {
            assert(more[k] == t[k + 1]);
        }
        lemma_literal(q, j, more, met, false);
        if c == '_' || c == '.' {
            lemma_escaped(q, i, c, met);
        } else {
            lemma_char(q, i, c, met);
        }
        if more.len() > 0 {
            let d = more[0];
            assert(d == t[1]);
            assert(escaped(more)[0] == if d == '_' || d == '.' {
                '\\'
            } else {
                d
            });
            lemma_at(q, j, escaped(more), 0);
        }
        lemma_unrepeated(q, j, exactly(c));
        lemma_step(
            q,
            i,
            met,
            first,
            exactly(c),
            j,
            met,
            exactly(c),
            j,
            literal(more_classes(), more),
            i + escaped(t).len(),
            met,
        );
        assert(class(seq![c], false, false).parts =~= seq![item(c)]);
        assert(exactly(c) == super::kv_regex::one((more_classes().exact)(c)));
    }
}

proof fn lemma_escaped_quoted(c: char, name: Text)
    requires
        c == '"' || c == '\'',
    ensures
        escaped(quoted_text(c, name)) == quoted_key(c, name),
{
    let t = quoted_text(c, name);
    assert(t.skip(1) =~= name + seq![c]);
    lemma_escaped_end(c, name);
    assert(escaped(t) =~= quoted_key(c, name));
}

proof fn lemma_escaped_end(c: char, name: Text)
    requires
        c == '"' || c == '\'',
    ensures
        escaped(name + seq![c]) == escaped(name) + seq![c],
    decreases name.len(),
{
    let t = name + seq![c];
    if name.len() == 0 {
        assert(t.skip(1) =~= Seq::<char>::empty());
        assert(escaped(t.skip(1)) =~= Seq::<char>::empty());
        assert(escaped(t) =~= escaped(name) + seq![c]);
    } else {
        assert(t.skip(1) =~= name.skip(1) + seq![c]);
        lemma_escaped_end(c, name.skip(1));
        assert(t[0] == name[0]);
        assert(escaped(t) =~= escaped(name) + seq![c]);
    }
}

proof fn lemma_names_part(q: Quoted, i: nat, name: Text, met: Met)
    requires
        has_at(q, i, names_text(name)),
        a_key(name),
    ensures
        part(jv(), q, i, fl(), met) == Some((names_tree(name), i + names_text(name).len(), met)),
        i + names_text(name).len() <= q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    let n0 = escaped(name);
    let n1 = quoted_key('"', name);
    let n2 = quoted_key('\'', name);
    let t4 = n2 + seq![')'];
    let t3 = seq!['|'] + t4;
    let t2 = n1 + t3;
    let t1 = seq!['|'] + t2;
    let t0 = n0 + t1;
    let j = i + 3;
    let a = j + n0.len();
    let b = a + 1 + n1.len();
    let e = b + 1 + n2.len();
    lemma_cut(q, i, seq!['(', '?', ':'], t0);
    lemma_cut(q, j, n0, t1);
    lemma_cut(q, a, seq!['|'], t2);
    lemma_cut(q, a + 1, n1, t3);
    lemma_cut(q, b, seq!['|'], t4);
    lemma_cut(q, b + 1, n2, seq![')']);
    lemma_at(q, a, seq!['|'], 0);
    lemma_at(q, b, seq!['|'], 0);
    lemma_at(q, e, seq![')'], 0);
    lemma_escaped_quoted('"', name);
    lemma_escaped_quoted('\'', name);
    let q1 = quoted_text('"', name);
    let q2 = quoted_text('\'', name);
    assert forall|k: int| 0 <= k < q1.len() implies kv_key(#[trigger] q1[k]) || q1[k] == '"'
        || q1[k] == '\'' by {
        if 0 < k <= name.len() {
            assert(q1[k] == name[k - 1]);
        }
    }
    assert forall|k: int| 0 <= k < q2.len() implies kv_key(#[trigger] q2[k]) || q2[k] == '"'
        || q2[k] == '\'' by {
        if 0 < k <= name.len() {
            assert(q2[k] == name[k - 1]);
        }
    }
    let m = more_classes();
    lemma_literal(q, b + 1, q2, met, true);
    lemma_last_alternative(q, b + 1, met, literal(m, q2), e, met);
    lemma_literal(q, a + 1, q1, met, true);
    lemma_alternative(q, a + 1, met, literal(m, q1), b, met, literal(m, q2), e, met);
    lemma_literal(q, j, name, met, true);
    lemma_alternative(
        q,
        j,
        met,
        literal(m, name),
        a,
        met,
        either(literal(m, q1), literal(m, q2)),
        e,
        met,
    );
    lemma_plain_group(q, i, met, names_tree(name), e, met);
}

/// `"([^"]*)"`.
proof fn lemma_quoted_alt(q: Quoted, i: nat, c: char, number: nat, met: Met, first: bool)
    requires
        has_at(q, i, quoted_alt_text(c)),
        c == '"' || c == '\'',
        number == met.groups + 1,
        ends(q, i + quoted_alt_text(c).len()),
    ensures
        read_row(jv(), q, i, fl(), met, first) == Some(
            (quoted_alt_tree(c, number), i + quoted_alt_text(c).len(), fl(), after(met)),
        ),
{
    let ms = not_ms(c);
    lemma_sound(ms);
    let cl = class_text(true, ms);
    let t3 = seq![')'] + seq![c];
    let t2 = seq!['*'] + t3;
    let t1 = cl + t2;
    let t0 = seq!['('] + t1;
    let k = i + 2 + cl.len();
    lemma_cut(q, i, seq![c], t0);
    lemma_cut(q, i + 1, seq!['('], t1);
    lemma_cut(q, i + 2, cl, t2);
    lemma_cut(q, k, seq!['*'], t3);
    lemma_cut(q, k + 1, seq![')'], seq![c]);
    lemma_at(q, i + 1, seq!['('], 0);
    lemma_at(q, k, seq!['*'], 0);
    lemma_at(q, k + 1, seq![')'], 0);
    lemma_at(q, k + 2, seq![c], 0);
    let within = super::kv_reads::opened_one(met);
    let one = one_of(ms, true);
    lemma_class(q, i + 2, true, ms, within);
    lemma_repeat(q, k, one, 0);
    lemma_end(q, k + 1, within, false);
    let held = single(repetition(one, 0));
    lemma_step(
        q,
        i + 2,
        within,
        true,
        one,
        k,
        within,
        repetition(one, 0),
        k + 1,
        Tree::Empty,
        k + 1,
        within,
    );
    lemma_last_alternative(q, i + 2, within, held, k + 1, within);
    lemma_group(q, i + 1, met, held, k + 1, within);
    let group = Tree::Group(Some(number), Box::new(held));
    assert(super::kv_reads::closed_one(within, number) == after(met));
    lemma_one_char(q, k + 2, c, after(met), false);
    lemma_unrepeated(q, k + 2, group);
    lemma_step(
        q,
        i + 1,
        met,
        false,
        group,
        k + 2,
        after(met),
        group,
        k + 2,
        single(exactly(c)),
        k + 3,
        after(met),
    );
    lemma_then(q, i, c, met, first, row(group, single(exactly(c))), k + 3, after(met));
}

/// The sign, the value and what may follow it.
proof fn lemma_value_part(q: Quoted, i: nat, met: Met)
    requires
        has_at(q, i, value_text()),
        met.groups == 0,
    ensures
        part(jv(), q, i, fl(), met) == Some(
            (value_tree(), i + value_text().len(), after(after(after(met)))),
        ),
        i + value_text().len() <= q.len(),
        at(q, i) == Some('('),
        !starts_flags(q, i),
{
    hide(sign_text);
    hide(raw_text);
    hide(quoted_alt_text);
    hide(class_text);
    hide(raw_tree);
    hide(sign_tree);
    hide(quoted_alt_tree);
    lemma_sound(space_ms());
    let n1 = quoted_alt_text('"');
    let n2 = quoted_alt_text('\'');
    let cs = class_text(false, space_ms());
    let t13 = seq![')'] + seq![')'];
    let t12 = seq!['$'] + t13;
    let t11 = seq!['|'] + t12;
    let t10 = cs + t11;
    let t9 = seq!['(', '?', '='] + t10;
    let t8 = seq![')'] + t9;
    let t7 = seq![')'] + t8;
    let t6 = raw_text() + t7;
    let t5 = seq!['('] + t6;
    let t4 = seq!['|'] + t5;
    let t3 = n2 + t4;
    let t2 = seq!['|'] + t3;
    let t1 = n1 + t2;
    let t0 = seq!['(', '?', ':'] + t1;
    let j = i + 3;
    let g = j + sign_text().len();
    let a1 = g + 3;
    let b1 = a1 + n1.len();
    let a2 = b1 + 1;
    let b2 = a2 + n2.len();
    let a3 = b2 + 1;
    let r = a3 + 1;
    let e = r + raw_text().len();
    let close = e + 1;
    let h = close + 1;
    let s = h + 3;
    let bar = s + cs.len();
    let dollar = bar + 1;
    let end = dollar + 2;
    lemma_cut(q, i, seq!['(', '?', ':'], sign_text() + t0);
    lemma_cut(q, j, sign_text(), t0);
    lemma_cut(q, g, seq!['(', '?', ':'], t1);
    lemma_cut(q, a1, n1, t2);
    lemma_cut(q, b1, seq!['|'], t3);
    lemma_cut(q, a2, n2, t4);
    lemma_cut(q, b2, seq!['|'], t5);
    lemma_cut(q, a3, seq!['('], t6);
    lemma_cut(q, r, raw_text(), t7);
    lemma_cut(q, e, seq![')'], t8);
    lemma_cut(q, close, seq![')'], t9);
    lemma_cut(q, h, seq!['(', '?', '='], t10);
    lemma_cut(q, s, cs, t11);
    lemma_cut(q, bar, seq!['|'], t12);
    lemma_cut(q, dollar, seq!['$'], t13);
    lemma_cut(q, dollar + 1, seq![')'], seq![')']);
    lemma_at(q, b1, seq!['|'], 0);
    lemma_at(q, b2, seq!['|'], 0);
    lemma_at(q, e, seq![')'], 0);
    lemma_at(q, close, seq![')'], 0);
    lemma_at(q, h, seq!['(', '?', '='], 0);
    lemma_at(q, bar, seq!['|'], 0);
    lemma_at(q, dollar + 1, seq![')'], 0);
    lemma_at(q, end, seq![')'], 0);
    let m1 = after(met);
    let m2 = after(m1);
    let m3 = after(m2);
    // The third form.
    let within = super::kv_reads::opened_one(m2);
    lemma_raw(q, r, within, true);
    lemma_last_alternative(q, r, within, raw_tree(), e, within);
    lemma_group(q, a3, m2, raw_tree(), e, within);
    let group = Tree::Group(Some(3nat), Box::new(raw_tree()));
    assert(super::kv_reads::closed_one(within, 3) == m3);
    lemma_unrepeated(q, e + 1, group);
    lemma_end(q, e + 1, m3, false);
    lemma_step(q, a3, m2, true, group, e + 1, m3, group, e + 1, Tree::Empty, e + 1, m3);
    lemma_last_alternative(q, a3, m2, single(group), close, m3);
    lemma_quoted_alt(q, a2, '\'', 2, m1, true);
    lemma_alternative(q, a2, m1, quoted_alt_tree('\'', 2), b2, m2, single(group), close, m3);
    lemma_quoted_alt(q, a1, '"', 1, met, true);
    let forms = either(quoted_alt_tree('"', 1), either(quoted_alt_tree('\'', 2), single(group)));
    lemma_alternative(
        q,
        a1,
        met,
        quoted_alt_tree('"', 1),
        b1,
        m1,
        either(quoted_alt_tree('\'', 2), single(group)),
        close,
        m3,
    );
    lemma_plain_group(q, g, met, forms, close, m3);
    // `(?=[\s,]|$)`.
    let spaces = one_of(space_ms(), false);
    let last = Tree::At(Place::LastLineEnd);
    lemma_place(q, dollar, '$', m3);
    lemma_unrepeated(q, dollar + 1, last);
    lemma_end(q, dollar + 1, m3, false);
    lemma_step(
        q,
        dollar,
        m3,
        true,
        last,
        dollar + 1,
        m3,
        last,
        dollar + 1,
        Tree::Empty,
        dollar + 1,
        m3,
    );
    lemma_last_alternative(q, dollar, m3, single(last), dollar + 1, m3);
    lemma_class(q, s, false, space_ms(), m3);
    lemma_unrepeated(q, bar, spaces);
    lemma_end(q, bar, m3, false);
    lemma_step(q, s, m3, true, spaces, bar, m3, spaces, bar, Tree::Empty, bar, m3);
    lemma_alternative(q, s, m3, single(spaces), bar, m3, single(last), dollar + 1, m3);
    let either_end = either(single(spaces), single(last));
    lemma_ahead(q, h, m3, either_end, dollar + 1, m3);
    // The row of the three.
    lemma_unrepeated(q, end, ahead_tree());
    lemma_end(q, end, m3, false);
    lemma_step(q, h, m3, false, ahead_tree(), end, m3, ahead_tree(), end, Tree::Empty, end, m3);
    lemma_unrepeated(q, h, forms);
    lemma_step(q, g, met, false, forms, h, m3, forms, h, single(ahead_tree()), end, m3);
    lemma_sign_part(q, j, met);
    lemma_unrepeated(q, g, sign_tree());
    lemma_step(
        q,
        j,
        met,
        true,
        sign_tree(),
        g,
        met,
        sign_tree(),
        g,
        row(forms, single(ahead_tree())),
        end,
        m3,
    );
    lemma_last_alternative(q, j, met, value_tree(), end, m3);
    lemma_plain_group(q, i, met, value_tree(), end, m3);
}

/// What is met before any of the pattern is read: no group, name or reference.
pub open spec fn nothing_met() -> Met {
    Met { groups: 0, closed: Seq::empty(), names: Seq::empty(), refers: false, by_number: false }
}

/// The flags of the term: `case` "exact" and none of `s`, `m` and `x`.
pub open spec fn given_flags() -> Flags {
    Flags { case: Case::Exact, dot: false, lines: false, spaced: false, swapped: false }
}

proof fn lemma_alternatives(q: Quoted, name: Text)
    requires
        has_at(q, 0, pattern(name)),
        q.len() == pattern(name).len(),
        a_key(name),
    ensures
        alternatives(jv(), q, 0, given_flags(), nothing_met()) == Some(
            (tree(name), q.len() as nat, after(after(after(nothing_met())))),
        ),
{
    hide(class_text);
    hide(skip_text);
    hide(behind_text);
    hide(names_text);
    hide(value_text);
    hide(part_tree);
    hide(names_tree);
    hide(value_tree);
    hide(behind_tree);
    lemma_sound(space_ms());
    let met = nothing_met();
    let m3 = after(after(after(met)));
    let cs = class_text(false, space_ms());
    let t5 = names_text(name) + value_text();
    let t4 = behind_text() + t5;
    let t3 = skip_text() + t4;
    let t2 = seq!['*'] + t3;
    let t1 = cs + t2;
    let t0 = seq!['^'] + t1;
    let c = 5nat;
    let star = c + cs.len();
    let sk = star + 1;
    let bh = sk + skip_text().len();
    let nm = bh + behind_text().len();
    let vl = nm + names_text(name).len();
    let end = vl + value_text().len();
    lemma_cut(q, 0, seq!['(', '?', 's', ')'], t0);
    lemma_cut(q, 4, seq!['^'], t1);
    lemma_cut(q, c, cs, t2);
    lemma_cut(q, star, seq!['*'], t3);
    lemma_cut(q, sk, skip_text(), t4);
    lemma_cut(q, bh, behind_text(), t5);
    lemma_cut(q, nm, names_text(name), value_text());
    assert(end == q.len());
    lemma_value_part(q, vl, met);
    lemma_unrepeated(q, end, value_tree());
    lemma_end(q, end, m3, false);
    lemma_step(q, vl, met, false, value_tree(), end, m3, value_tree(), end, Tree::Empty, end, m3);
    lemma_names_part(q, nm, name, met);
    lemma_unrepeated(q, vl, names_tree(name));
    let r4 = single(value_tree());
    lemma_step(q, nm, met, false, names_tree(name), vl, met, names_tree(name), vl, r4, end, m3);
    let r3 = row(names_tree(name), r4);
    lemma_behind_part(q, bh, met);
    lemma_unrepeated(q, nm, behind_tree());
    lemma_step(q, bh, met, false, behind_tree(), nm, met, behind_tree(), nm, r3, end, m3);
    let r2 = row(behind_tree(), r3);
    lemma_skip_part(q, sk, met);
    let inner = row(part_tree(), single(repetition(one_of(space_ms(), false), 1)));
    let sstar = (bh - 1) as nat;
    lemma_at(q, bh, behind_text(), 0);
    lemma_repeat(q, sstar, inner, 0);
    lemma_step(q, sk, met, false, inner, sstar, met, skip_tree(), bh, r2, end, m3);
    let r1 = row(skip_tree(), r2);
    let spaces = one_of(space_ms(), false);
    lemma_class(q, c, false, space_ms(), met);
    lemma_at(q, star, seq!['*'], 0);
    lemma_at(q, sk, skip_text(), 0);
    lemma_repeat(q, star, spaces, 0);
    lemma_step(q, c, met, false, spaces, star, met, repetition(spaces, 0), sk, r1, end, m3);
    let r0 = row(repetition(spaces, 0), r1);
    let start = Tree::At(Place::Start);
    lemma_place(q, 4, '^', met);
    lemma_at(q, c, cs, 0);
    lemma_unrepeated(q, c, start);
    lemma_step(q, 4, met, true, start, c, met, start, c, r0, end, m3);
    // The flags `(?s)`, which hold for the rest.
    let w = seq!['(', '?', 's', ')'];
    lemma_at(q, 0, w, 0);
    lemma_at(q, 0, w, 1);
    lemma_at(q, 0, w, 2);
    lemma_at(q, 0, w, 3);
    reveal_with_fuel(opentide_semantics::perl::flags, 3);
    row_is(jv(), q, 0, given_flags(), met, true);
    alternatives_is(jv(), q, 0, given_flags(), met);
}

/// No `\` stands last or before `Q` or `E`, so that nothing of it is quoted.
pub open spec fn marked(t: Text) -> bool {
    forall|i: int|
        0 <= i < t.len() && #[trigger] t[i] == '\\' ==> i + 1 < t.len() && t[i + 1] != 'Q' && t[i
            + 1] != 'E'
}

pub(super) proof fn lemma_join(a: Text, b: Text)
    requires
        marked(a),
        marked(b),
    ensures
        marked(a + b),
{
    let t = a + b;
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] == '\\' implies i + 1 < t.len() && t[i
        + 1] != 'Q' && t[i + 1] != 'E' by {
        if i < a.len() {
            assert(a[i] == '\\');
            assert(t[i + 1] == a[i + 1]);
        } else {
            let k = i - a.len();
            assert(b[k] == '\\');
            assert(t[i + 1] == b[k + 1]);
        }
    }
}

/// A character in front that is no `\`.
pub(super) proof fn lemma_front(c: char, t: Text)
    requires
        c != '\\',
        marked(t),
    ensures
        marked(seq![c] + t),
{
    assert(marked(seq![c]));
    lemma_join(seq![c], t);
}

pub(super) proof fn lemma_unquoted(t: Text)
    requires
        marked(t),
    ensures
        unquoted(jv(), t, false) == Some(t.map_values(|c: char| (c, false))),
    decreases t.len(),
{
    let plain = |c: char| (c, false);
    if t.len() == 0 {
        assert(t.map_values(plain) =~= Seq::empty());
    } else {
        let two = t.len() > 1 && t[0] == '\\';
        let k: int = if two {
            2
        } else {
            1
        };
        if two {
            assert(t[1] != 'Q' && t[1] != 'E');
        }
        let rest = t.skip(k);
        assert forall|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == '\\' implies i + 1
            < rest.len() && rest[i + 1] != 'Q' && rest[i + 1] != 'E' by {
            assert(t[i + k] == '\\');
            assert(rest[i + 1] == t[i + k + 1]);
        }
        lemma_unquoted(rest);
        if two {
            assert(seq![(t[0], false), (t[1], false)] + rest.map_values(plain) =~= t.map_values(
                plain,
            ));
        } else {
            assert(t[0] != '\\') by {
                if t[0] == '\\' {
                    assert(t.len() > 1);
                }
            }
            assert(seq![(t[0], false)] + rest.map_values(plain) =~= t.map_values(plain));
        }
    }
}

/// The members of a class and its `]`.
proof fn lemma_members_marked(ms: Seq<(bool, char)>)
    requires
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] sound(ms[i]),
        forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).1 != 'Q' && ms[i].1 != 'E',
    ensures
        marked(spelled(ms) + seq![']']),
        (spelled(ms) + seq![']'])[0] != 'Q',
        (spelled(ms) + seq![']'])[0] != 'E',
    decreases ms.len(),
{
    let all = spelled(ms) + seq![']'];
    if ms.len() == 0 {
        assert(all =~= seq![']']);
    } else {
        let more = ms.skip(1);
        assert forall|i: int| 0 <= i < more.len() implies #[trigger] sound(more[i]) by {
            assert(more[i] == ms[i + 1]);
        }
        assert forall|i: int| 0 <= i < more.len() implies (#[trigger] more[i]).1 != 'Q' && more[i].1
            != 'E' by {
            assert(more[i] == ms[i + 1]);
        }
        lemma_members_marked(more);
        let tail = spelled(more) + seq![']'];
        let m = ms[0];
        assert(sound(m));
        assert(all =~= spell(m) + tail);
        if m.0 {
            assert(all =~= seq!['\\'] + (seq![m.1] + tail));
            let after_first = seq![m.1] + tail;
            assert(marked(after_first)) by {
                assert forall|i: int|
                    0 <= i < after_first.len() && #[trigger] after_first[i] == '\\' implies i + 1
                    < after_first.len() && after_first[i + 1] != 'Q' && after_first[i + 1]
                    != 'E' by {
                    if i == 0 {
                        assert(after_first[1] == tail[0]);
                    } else {
                        assert(tail[i - 1] == '\\');
                        assert(after_first[i + 1] == tail[i]);
                    }
                }
            }
            assert forall|i: int| 0 <= i < all.len() && #[trigger] all[i] == '\\' implies i + 1
                < all.len() && all[i + 1] != 'Q' && all[i + 1] != 'E' by {
                if i == 0 {
                    assert(all[1] == m.1);
                } else {
                    assert(after_first[i - 1] == '\\');
                    assert(all[i + 1] == after_first[i]);
                }
            }
        } else {
            lemma_front(m.1, tail);
        }
    }
}

proof fn lemma_class_marked(negated: bool, ms: Seq<(bool, char)>)
    requires
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] sound(ms[i]),
        forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).1 != 'Q' && ms[i].1 != 'E',
    ensures
        marked(class_text(negated, ms)),
{
    lemma_members_marked(ms);
    let tail = spelled(ms) + seq![']'];
    if negated {
        lemma_front('^', tail);
        lemma_front('[', seq!['^'] + tail);
    } else {
        lemma_front('[', tail);
    }
}

pub(super) proof fn lemma_classes_marked()
    ensures
        marked(class_text(false, space_ms())),
        marked(class_text(true, word_ms())),
        marked(class_text(true, key_ms())),
        marked(class_text(true, plain_ms())),
        marked(class_text(true, name_ms('"'))),
        marked(class_text(true, name_ms('\''))),
        marked(class_text(true, in_ms('"'))),
        marked(class_text(true, in_ms('\''))),
        marked(class_text(true, not_ms('"'))),
        marked(class_text(true, not_ms('\''))),
        marked(class_text(false, mark_ms())),
{
    lemma_class_marked(false, space_ms());
    lemma_class_marked(true, word_ms());
    lemma_class_marked(true, key_ms());
    lemma_class_marked(true, plain_ms());
    lemma_class_marked(true, name_ms('"'));
    lemma_class_marked(true, name_ms('\''));
    lemma_class_marked(true, in_ms('"'));
    lemma_class_marked(true, in_ms('\''));
    lemma_class_marked(true, not_ms('"'));
    lemma_class_marked(true, not_ms('\''));
    lemma_class_marked(false, mark_ms());
}

proof fn lemma_raw_marked()
    ensures
        marked(raw_text()),
{
    hide(class_text);
    lemma_classes_marked();
    let many = many_text(plain_ms());
    lemma_join(class_text(true, plain_ms()), seq!['+']);
    let t6 = class_text(false, mark_ms()) + seq![')'];
    lemma_join(class_text(false, mark_ms()), seq![')']);
    let t5 = seq!['(', '?', '<', '!'] + t6;
    lemma_join(seq!['(', '?', '<', '!'], t6);
    lemma_front('*', t5);
    let t4 = seq!['*'] + t5;
    lemma_front(')', t4);
    let t3 = seq![')'] + t4;
    lemma_join(many, t3);
    let t2 = many + t3;
    lemma_front('=', t2);
    let t1 = seq!['='] + t2;
    lemma_join(seq!['(', '?', ':'], t1);
    lemma_join(many, seq!['(', '?', ':'] + t1);
}

proof fn lemma_between_marked(c: char, ms: Seq<(bool, char)>, sign: char)
    requires
        c == '"' || c == '\'',
        sign == '+' || sign == '*',
        marked(class_text(true, ms)),
    ensures
        marked(between_text(c, ms, sign)),
{
    hide(class_text);
    lemma_join(seq![sign], seq![c]);
    lemma_join(class_text(true, ms), seq![sign] + seq![c]);
    lemma_front(c, class_text(true, ms) + (seq![sign] + seq![c]));
}

proof fn lemma_sign_marked()
    ensures
        marked(sign_text()),
{
    assert(marked(sign_text()));
}

/// `(?:a|b|c)`.
proof fn lemma_three_marked(a: Text, b: Text, c: Text)
    requires
        marked(a),
        marked(b),
        marked(c),
    ensures
        marked(seq!['(', '?', ':'] + (a + (seq!['|'] + (b + (seq!['|'] + (c + seq![')'])))))),
{
    lemma_join(c, seq![')']);
    lemma_front('|', c + seq![')']);
    lemma_join(b, seq!['|'] + (c + seq![')']));
    lemma_front('|', b + (seq!['|'] + (c + seq![')'])));
    lemma_join(a, seq!['|'] + (b + (seq!['|'] + (c + seq![')']))));
    lemma_join(seq!['(', '?', ':'], a + (seq!['|'] + (b + (seq!['|'] + (c + seq![')'])))));
}

proof fn lemma_given_marked()
    ensures
        marked(given_text()),
{
    hide(class_text);
    hide(raw_text);
    hide(between_text);
    lemma_classes_marked();
    lemma_between_marked('"', in_ms('"'), '*');
    lemma_between_marked('\'', in_ms('\''), '*');
    lemma_raw_marked();
    lemma_three_marked(
        between_text('"', in_ms('"'), '*'),
        between_text('\'', in_ms('\''), '*'),
        raw_text(),
    );
}

pub(super) proof fn lemma_part_marked()
    ensures
        marked(part_text()),
{
    hide(class_text);
    hide(given_text);
    hide(sign_text);
    hide(between_text);
    lemma_classes_marked();
    lemma_between_marked('"', name_ms('"'), '+');
    lemma_between_marked('\'', name_ms('\''), '+');
    lemma_join(class_text(true, key_ms()), seq!['+']);
    lemma_three_marked(
        between_text('"', name_ms('"'), '+'),
        between_text('\'', name_ms('\''), '+'),
        many_text(key_ms()),
    );
    lemma_given_marked();
    lemma_sign_marked();
    lemma_join(given_text(), seq![')']);
    lemma_join(sign_text(), given_text() + seq![')']);
    lemma_join(seq!['(', '?', ':'], sign_text() + (given_text() + seq![')']));
    let wm = many_text(word_ms());
    lemma_join(class_text(true, word_ms()), seq!['+']);
    lemma_join(wm, seq![')']);
    lemma_front('|', wm + seq![')']);
    lemma_join(pair_text(), seq!['|'] + (wm + seq![')']));
    lemma_join(keys_text(), pair_text() + (seq!['|'] + (wm + seq![')'])));
    lemma_join(seq!['(', '?', ':'], keys_text() + (pair_text() + (seq!['|'] + (wm + seq![')']))));
}

proof fn lemma_escaped_marked(t: Text)
    requires
        forall|k: int| 0 <= k < t.len() ==> kv_key(#[trigger] t[k]) || t[k] == '"' || t[k] == '\'',
    ensures
        marked(escaped(t)),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(marked(escaped(t)));
    } else {
        let more = t.skip(1);
        assert forall|k: int| 0 <= k < more.len() implies kv_key(#[trigger] more[k]) || more[k]
            == '"' || more[k] == '\'' by {
            assert(more[k] == t[k + 1]);
        }
        lemma_escaped_marked(more);
        let c = t[0];
        assert(kv_key(c) || c == '"' || c == '\'');
        let head = if c == '_' || c == '.' {
            seq!['\\', c]
        } else {
            seq![c]
        };
        assert(marked(head));
        lemma_join(head, escaped(more));
    }
}

proof fn lemma_quoted_alt_marked(c: char)
    requires
        c == '"' || c == '\'',
    ensures
        marked(quoted_alt_text(c)),
{
    hide(class_text);
    lemma_classes_marked();
    let cl = class_text(true, not_ms(c));
    lemma_front(')', seq![c]);
    lemma_front('*', seq![')'] + seq![c]);
    lemma_join(cl, seq!['*'] + (seq![')'] + seq![c]));
    lemma_front('(', cl + (seq!['*'] + (seq![')'] + seq![c])));
    lemma_front(c, seq!['('] + (cl + (seq!['*'] + (seq![')'] + seq![c]))));
}

proof fn lemma_value_marked()
    ensures
        marked(value_text()),
{
    hide(class_text);
    hide(sign_text);
    hide(raw_text);
    hide(quoted_alt_text);
    lemma_classes_marked();
    lemma_sign_marked();
    lemma_raw_marked();
    lemma_quoted_alt_marked('"');
    lemma_quoted_alt_marked('\'');
    let n1 = quoted_alt_text('"');
    let n2 = quoted_alt_text('\'');
    let cs = class_text(false, space_ms());
    let t13 = seq![')'] + seq![')'];
    let t12 = seq!['$'] + t13;
    lemma_front('$', t13);
    let t11 = seq!['|'] + t12;
    lemma_front('|', t12);
    let t10 = cs + t11;
    lemma_join(cs, t11);
    let t9 = seq!['(', '?', '='] + t10;
    lemma_join(seq!['(', '?', '='], t10);
    let t8 = seq![')'] + t9;
    lemma_front(')', t9);
    let t7 = seq![')'] + t8;
    lemma_front(')', t8);
    let t6 = raw_text() + t7;
    lemma_join(raw_text(), t7);
    let t5 = seq!['('] + t6;
    lemma_front('(', t6);
    let t4 = seq!['|'] + t5;
    lemma_front('|', t5);
    let t3 = n2 + t4;
    lemma_join(n2, t4);
    let t2 = seq!['|'] + t3;
    lemma_front('|', t3);
    let t1 = n1 + t2;
    lemma_join(n1, t2);
    let t0 = seq!['(', '?', ':'] + t1;
    lemma_join(seq!['(', '?', ':'], t1);
    lemma_join(sign_text(), t0);
    lemma_join(seq!['(', '?', ':'], sign_text() + t0);
}

proof fn lemma_pattern_marked(name: Text)
    requires
        a_key(name),
    ensures
        marked(pattern(name)),
{
    hide(class_text);
    hide(part_text);
    hide(value_text);
    lemma_classes_marked();
    lemma_part_marked();
    lemma_value_marked();
    let cs = class_text(false, space_ms());
    // The key.
    lemma_escaped_marked(name);
    let q1 = quoted_text('"', name);
    let q2 = quoted_text('\'', name);
    assert forall|k: int| 0 <= k < q1.len() implies kv_key(#[trigger] q1[k]) || q1[k] == '"'
        || q1[k] == '\'' by {
        if 0 < k <= name.len() {
            assert(q1[k] == name[k - 1]);
        }
    }
    assert forall|k: int| 0 <= k < q2.len() implies kv_key(#[trigger] q2[k]) || q2[k] == '"'
        || q2[k] == '\'' by {
        if 0 < k <= name.len() {
            assert(q2[k] == name[k - 1]);
        }
    }
    lemma_escaped_marked(q1);
    lemma_escaped_marked(q2);
    lemma_escaped_quoted('"', name);
    lemma_escaped_quoted('\'', name);
    lemma_three_marked(escaped(name), quoted_key('"', name), quoted_key('\'', name));
    // `(?:part[\s,]+)*`.
    let t3 = seq![')'] + seq!['*'];
    lemma_front(')', seq!['*']);
    lemma_front('+', t3);
    lemma_join(cs, seq!['+'] + t3);
    lemma_join(part_text(), cs + (seq!['+'] + t3));
    lemma_join(seq!['(', '?', ':'], part_text() + (cs + (seq!['+'] + t3)));
    assert(marked(behind_text()));
    lemma_join(names_text(name), value_text());
    lemma_join(behind_text(), names_text(name) + value_text());
    lemma_join(skip_text(), behind_text() + (names_text(name) + value_text()));
    let t2 = skip_text() + (behind_text() + (names_text(name) + value_text()));
    lemma_front('*', t2);
    lemma_join(cs, seq!['*'] + t2);
    lemma_front('^', cs + (seq!['*'] + t2));
    lemma_join(seq!['(', '?', 's', ')'], seq!['^'] + (cs + (seq!['*'] + t2)));
}

pub(super) proof fn lemma_kept(names: Seq<(Text, nat)>, t: Tree)
    ensures
        keeping(Kept::All, names, t) == t,
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) => {
            lemma_kept(names, *a);
            lemma_kept(names, *b);
        },
        Tree::Group(_, a)
        | Tree::Repeat(a, _, _, _, _)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _) => {
            lemma_kept(names, *a);
        },
        _ => {},
    }
}

/// What the engines agree on, how many groups it holds and the fewest characters it takes.
pub open spec fn known(t: Tree, groups: nat, least: nat) -> bool {
    agreed(jv(), t) && captures(t) == groups && narrowest(t) == least
}

pub(super) proof fn lemma_known_row(a: Tree, b: Tree, g: nat, n: nat, h: nat, m: nat)
    requires
        known(a, g, n),
        known(b, h, m),
    ensures
        known(row(a, b), g + h, n + m),
{
}

pub(super) proof fn lemma_known_either(a: Tree, b: Tree, g: nat, n: nat, h: nat, m: nat)
    requires
        known(a, g, n),
        known(b, h, m),
    ensures
        known(
            either(a, b),
            g + h,
            if n <= m {
                n
            } else {
                m
            },
        ),
{
}

/// A tree without groups repeats none.
proof fn lemma_no_groups(t: Tree)
    requires
        captures(t) == 0,
    ensures
        !repeats_group(t),
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) | Tree::Both(a, b) => {
            lemma_no_groups(*a);
            lemma_no_groups(*b);
        },
        Tree::Repeat(a, _, _, _, _)
        | Tree::Group(_, a)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _)
        | Tree::Not(a) => {
            lemma_no_groups(*a);
        },
        _ => {},
    }
}

proof fn lemma_known_group(a: Tree, number: nat, n: nat)
    requires
        known(a, 0, n),
    ensures
        known(Tree::Group(Some(number), Box::new(a)), 1, n),
{
}

proof fn lemma_known_quoted(c: char, number: nat)
    ensures
        known(quoted_alt_tree(c, number), 1, 2),
{
    let one = one_of(not_ms(c), true);
    lemma_known_leaf(one);
    lemma_known_repeat(one, 1, 0);
    assert(1nat * 0nat == 0nat);
    lemma_known_single(repetition(one, 0), 0, 0);
    let held = single(repetition(one, 0));
    lemma_known_group(held, number, 0);
    let group = Tree::Group(Some(number), Box::new(held));
    let q = exactly(c);
    lemma_known_leaf(q);
    lemma_known_single(q, 0, 1);
    lemma_known_row(group, single(q), 1, 0, 0, 1);
    lemma_known_row(q, row(group, single(q)), 0, 1, 1, 1);
}

pub(super) proof fn lemma_known_repeat(a: Tree, n: nat, least: nat)
    requires
        known(a, 0, n),
        n > 0,
        !(a is At || a is Ahead || a is Behind),
    ensures
        known(repetition(a, least), 0, n * least),
{
    lemma_no_groups(a);
    assert(may_repeat(jv(), a, least, None, How::Greedy));
}

pub(super) proof fn lemma_known_leaf(t: Tree)
    requires
        t is Empty || t is At || t is One,
    ensures
        known(
            t,
            0,
            if t is One {
                1
            } else {
                0
            },
        ),
{
}

/// One character, then the end of its row.
pub(super) proof fn lemma_known_single(t: Tree, g: nat, n: nat)
    requires
        known(t, g, n),
    ensures
        known(single(t), g, n),
{
    lemma_known_leaf(Tree::Empty);
    lemma_known_row(t, Tree::Empty, g, n, 0, 0);
}

proof fn lemma_known_between(c: char, ms: Seq<(bool, char)>, least: nat)
    requires
        least <= 1,
    ensures
        known(between_tree(c, ms, least), 0, 2 + least),
{
    let q = exactly(c);
    let one = one_of(ms, true);
    lemma_known_leaf(q);
    lemma_known_leaf(one);
    lemma_known_single(q, 0, 1);
    lemma_known_repeat(one, 1, least);
    assert(1nat * least == least) by (nonlinear_arith);
    lemma_known_row(repetition(one, least), single(q), 0, least, 0, 1);
    lemma_known_row(q, row(repetition(one, least), single(q)), 0, 1, 0, least + 1);
}

proof fn lemma_known_raw()
    ensures
        known(raw_tree(), 0, 1),
{
    let one = one_of(plain_ms(), true);
    let eq = exactly('=');
    let marks = one_of(mark_ms(), false);
    lemma_known_leaf(one);
    lemma_known_leaf(eq);
    lemma_known_leaf(marks);
    lemma_known_repeat(one, 1, 1);
    lemma_known_single(repetition(one, 1), 0, 1);
    lemma_known_row(eq, single(repetition(one, 1)), 0, 1, 0, 1);
    let more = row(eq, single(repetition(one, 1)));
    lemma_known_repeat(more, 2, 0);
    lemma_known_single(marks, 0, 1);
    let behind = Tree::Behind(Box::new(single(marks)), true, 1, 1);
    assert(known(behind, 0, 0));
    lemma_known_single(behind, 0, 0);
    lemma_known_row(repetition(more, 0), single(behind), 0, 0, 0, 0);
    lemma_known_row(repetition(one, 1), row(repetition(more, 0), single(behind)), 0, 1, 0, 0);
}

pub(super) proof fn lemma_known_part()
    ensures
        known(part_tree(), 0, 1),
{
    hide(raw_tree);
    hide(between_tree);
    hide(known);
    let sp = exactly(' ');
    let eq = exactly('=');
    lemma_known_leaf(sp);
    lemma_known_leaf(eq);
    lemma_known_single(sp, 0, 1);
    lemma_known_single(eq, 0, 1);
    lemma_known_row(eq, single(sp), 0, 1, 0, 1);
    lemma_known_row(sp, row(eq, single(sp)), 0, 1, 0, 2);
    lemma_known_either(row(sp, row(eq, single(sp))), single(eq), 0, 3, 0, 1);
    lemma_known_raw();
    lemma_known_between('"', in_ms('"'), 0);
    lemma_known_between('\'', in_ms('\''), 0);
    lemma_known_either(between_tree('\'', in_ms('\''), 0), raw_tree(), 0, 2, 0, 1);
    lemma_known_either(
        between_tree('"', in_ms('"'), 0),
        either(between_tree('\'', in_ms('\''), 0), raw_tree()),
        0,
        2,
        0,
        1,
    );
    lemma_known_single(given_tree(), 0, 1);
    lemma_known_row(sign_tree(), single(given_tree()), 0, 1, 0, 1);
    let pair = row(sign_tree(), single(given_tree()));
    lemma_known_single(pair, 0, 2);
    let kk = one_of(key_ms(), true);
    lemma_known_leaf(kk);
    lemma_known_repeat(kk, 1, 1);
    lemma_known_single(repetition(kk, 1), 0, 1);
    lemma_known_between('"', name_ms('"'), 1);
    lemma_known_between('\'', name_ms('\''), 1);
    lemma_known_either(between_tree('\'', name_ms('\''), 1), single(repetition(kk, 1)), 0, 3, 0, 1);
    lemma_known_either(
        between_tree('"', name_ms('"'), 1),
        either(between_tree('\'', name_ms('\''), 1), single(repetition(kk, 1))),
        0,
        3,
        0,
        1,
    );
    lemma_known_row(keys_tree(), single(pair), 0, 1, 0, 2);
    let w = one_of(word_ms(), true);
    lemma_known_leaf(w);
    lemma_known_repeat(w, 1, 1);
    lemma_known_single(repetition(w, 1), 0, 1);
    lemma_known_either(row(keys_tree(), single(pair)), single(repetition(w, 1)), 0, 3, 0, 1);
}

proof fn lemma_known_literal(t: Text)
    ensures
        known(literal(more_classes(), t), 0, t.len()),
    decreases t.len(),
{
    if t.len() == 0 {
        lemma_known_leaf(Tree::Empty);
    } else {
        let head = super::kv_regex::one((more_classes().exact)(t[0]));
        lemma_known_leaf(head);
        lemma_known_literal(t.skip(1));
        lemma_known_row(head, literal(more_classes(), t.skip(1)), 0, 1, 0, t.skip(1).len());
    }
}

proof fn lemma_agreed(name: Text)
    ensures
        agreed(jv(), tree(name)),
{
    hide(part_tree);
    hide(raw_tree);
    let spaces = one_of(space_ms(), false);
    lemma_known_leaf(spaces);
    lemma_known_repeat(spaces, 1, 0);
    lemma_known_repeat(spaces, 1, 1);
    // The parts before the key.
    lemma_known_part();
    let seps = repetition(spaces, 1);
    lemma_known_single(seps, 0, 1);
    lemma_known_row(part_tree(), single(seps), 0, 1, 0, 1);
    let inner = row(part_tree(), single(seps));
    assert(!(inner is At || inner is Ahead || inner is Behind));
    lemma_known_repeat(inner, 2, 0);
    // The behind before the key.
    let sp = exactly(' ');
    let eq = exactly('=');
    lemma_known_leaf(sp);
    lemma_known_leaf(eq);
    lemma_known_single(sp, 0, 1);
    lemma_known_row(eq, single(sp), 0, 1, 0, 1);
    lemma_known_row(sp, row(eq, single(sp)), 0, 1, 0, 2);
    assert(known(behind_tree(), 0, 0));
    // The key.
    let q1 = quoted_text('"', name);
    let q2 = quoted_text('\'', name);
    let m = more_classes();
    lemma_known_literal(name);
    lemma_known_literal(q1);
    lemma_known_literal(q2);
    lemma_known_either(literal(m, q1), literal(m, q2), 0, q1.len(), 0, q2.len());
    let both = either(literal(m, q1), literal(m, q2));
    let shortest = if q1.len() <= q2.len() {
        q1.len()
    } else {
        q2.len()
    };
    lemma_known_either(literal(m, name), both, 0, name.len(), 0, shortest);
    assert(agreed(jv(), names_tree(name)));
    // The value.
    lemma_known_raw();
    lemma_known_group(raw_tree(), 3, 1);
    let group = Tree::Group(Some(3nat), Box::new(raw_tree()));
    lemma_known_single(group, 1, 1);
    lemma_known_quoted('"', 1);
    lemma_known_quoted('\'', 2);
    lemma_known_either(quoted_alt_tree('\'', 2), single(group), 1, 2, 1, 1);
    let two = either(quoted_alt_tree('\'', 2), single(group));
    lemma_known_either(quoted_alt_tree('"', 1), two, 1, 2, 2, 1);
    let forms = either(quoted_alt_tree('"', 1), two);
    lemma_known_single(spaces, 0, 1);
    let last = Tree::At(Place::LastLineEnd);
    lemma_known_leaf(last);
    lemma_known_single(last, 0, 0);
    lemma_known_either(single(spaces), single(last), 0, 1, 0, 0);
    assert(known(ahead_tree(), 0, 0));
    lemma_known_single(ahead_tree(), 0, 0);
    lemma_known_row(forms, single(ahead_tree()), 3, 1, 0, 0);
    lemma_known_leaf(sp);
    lemma_known_single(eq, 0, 1);
    lemma_known_either(row(sp, row(eq, single(sp))), single(eq), 0, 3, 0, 1);
    lemma_known_row(sign_tree(), row(forms, single(ahead_tree())), 0, 1, 3, 1);
    assert(agreed(jv(), value_tree()));
    // The row of all of it.
    lemma_known_leaf(Tree::Empty);
    let r4 = single(value_tree());
    assert(agreed(jv(), r4));
    let r3 = row(names_tree(name), r4);
    assert(agreed(jv(), r3));
    let r2 = row(behind_tree(), r3);
    assert(agreed(jv(), r2));
    assert(known(skip_tree(), 0, 0));
    let r1 = row(skip_tree(), r2);
    assert(agreed(jv(), r1));
    let r0 = row(repetition(spaces, 0), r1);
    assert(agreed(jv(), r0));
    lemma_known_leaf(Tree::At(Place::Start));
}

proof fn lemma_members(ms: Seq<(bool, char)>)
    ensures
        members(ms) == ms.map_values(|m: (bool, char)| meant(m)),
    decreases ms.len(),
{
    let f = |m: (bool, char)| meant(m);
    if ms.len() == 0 {
        assert(members(ms) =~= ms.map_values(f));
    } else {
        lemma_members(ms.skip(1));
        assert(members(ms) =~= ms.map_values(f));
    }
}

/// The classes are those of [`value_classes`] and [`more_classes`].
pub(super) proof fn lemma_same_classes()
    ensures
        members(space_ms()) == value_classes().ends.parts,
        members(word_ms()) == more_classes().word.parts,
        members(key_ms()) == more_classes().key.parts,
        members(plain_ms()) == value_classes().plain.parts,
        members(name_ms('"')) == more_classes().key_double.parts,
        members(name_ms('\'')) == more_classes().key_single.parts,
        members(in_ms('"')) == more_classes().in_double.parts,
        members(in_ms('\'')) == more_classes().in_single.parts,
        members(not_ms('"')) == value_classes().not_double.parts,
        members(not_ms('\'')) == value_classes().not_single.parts,
        members(mark_ms()) == value_classes().marks.parts,
        seq![item('=')] == value_classes().equals.parts,
        seq![item(' ')] == more_classes().space.parts,
        seq![item('"')] == value_classes().double.parts,
        seq![item('\'')] == value_classes().single.parts,
{
    lemma_members(space_ms());
    lemma_members(word_ms());
    lemma_members(key_ms());
    lemma_members(plain_ms());
    lemma_members(name_ms('"'));
    lemma_members(name_ms('\''));
    lemma_members(in_ms('"'));
    lemma_members(in_ms('\''));
    lemma_members(not_ms('"'));
    lemma_members(not_ms('\''));
    lemma_members(mark_ms());
    assert(members(space_ms()) =~= value_classes().ends.parts);
    assert(members(word_ms()) =~= more_classes().word.parts);
    assert(members(key_ms()) =~= more_classes().key.parts);
    assert(members(plain_ms()) =~= value_classes().plain.parts);
    assert(members(name_ms('"')) =~= more_classes().key_double.parts);
    assert(members(name_ms('\'')) =~= more_classes().key_single.parts);
    assert(members(in_ms('"')) =~= more_classes().in_double.parts);
    assert(members(in_ms('\'')) =~= more_classes().in_single.parts);
    assert(members(not_ms('"')) =~= value_classes().not_double.parts);
    assert(members(not_ms('\'')) =~= value_classes().not_single.parts);
    assert(members(mark_ms()) =~= value_classes().marks.parts);
    assert(seq![item('=')] =~= value_classes().equals.parts);
    assert(seq![item(' ')] =~= more_classes().space.parts);
    assert(seq![item('"')] =~= value_classes().double.parts);
    assert(seq![item('\'')] =~= value_classes().single.parts);
}

pub(super) proof fn lemma_same_part()
    ensures
        lean(part_tree()) == lean(super::kv_part::part(value_classes(), more_classes(), false)),
{
    lemma_same_classes();
    let k = value_classes();
    let m = more_classes();
    reveal_with_fuel(lean, 8);
    assert(lean(raw_tree()) == lean(super::kv_part::raw(k, false)));
    assert(lean(given_tree()) == lean(super::kv_part::given(k, m, false)));
    assert(lean(sign_tree()) == lean(super::kv_part::sign(k, m)));
    assert(lean(keys_tree()) == lean(super::kv_part::keys(k, m, false)));
}

proof fn lemma_same_value()
    ensures
        lean(value_tree()) == lean(
            row(
                super::kv_part::sign(value_classes(), more_classes()),
                super::kv_regex::value(value_classes(), Place::LastLineEnd, false),
            ),
        ),
{
    lemma_same_classes();
    let k = value_classes();
    let m = more_classes();
    reveal_with_fuel(lean, 8);
    assert(lean(sign_tree()) == lean(super::kv_part::sign(k, m)));
    assert(lean(raw_tree()) == lean(
        row(
            super::kv_regex::many(k.plain, 1, false),
            row(
                Tree::Repeat(
                    Box::new(
                        row(
                            super::kv_regex::one(k.equals),
                            super::kv_regex::many(k.plain, 1, false),
                        ),
                    ),
                    0,
                    None,
                    How::Greedy,
                    false,
                ),
                Tree::Behind(Box::new(super::kv_regex::one(k.marks)), true, 1, 1),
            ),
        ),
    ));
    let forms = either(
        quoted_alt_tree('"', 1),
        either(quoted_alt_tree('\'', 2), single(Tree::Group(Some(3nat), Box::new(raw_tree())))),
    );
    assert(lean(forms) == lean(super::kv_regex::forms(k, false)));
    assert(lean(ahead_tree()) == lean(
        Tree::Ahead(
            Box::new(either(super::kv_regex::one(k.ends), Tree::At(Place::LastLineEnd))),
            false,
        ),
    ));
}

/// [`tree`] is [`whole`] but for the empty ends of rows.
proof fn lemma_same(name: Text)
    ensures
        lean(tree(name)) == lean(
            whole(value_classes(), more_classes(), name, Place::LastLineEnd, false),
        ),
{
    hide(part_tree);
    hide(value_tree);
    hide(super::kv_part::part);
    hide(super::kv_part::sign);
    hide(super::kv_regex::value);
    hide(literal);
    let k = value_classes();
    let m = more_classes();
    lemma_same_classes();
    lemma_same_part();
    lemma_same_value();
    reveal_with_fuel(lean, 8);
}

/// `read_perl` reads `kvParse()`'s expression for a key, with the flags of the term and
/// with what a group holds asked for, into a tree that leads as [`whole`] leads.
pub proof fn lemma_reads(name: Text)
    requires
        a_key(name),
    ensures
        read_perl(jv(), pattern(name), given_flags(), true) matches Some(p) && p.groups == 3
            && p.tree == tree(name) && (forall|s: Text, st: State| #[trigger]
            outcomes(p.tree, s, st) == outcomes(
                whole(value_classes(), more_classes(), name, Place::LastLineEnd, false),
                s,
                st,
            )),
{
    hide(pattern);
    let t = pattern(name);
    let q = t.map_values(|c: char| (c, false));
    lemma_pattern_marked(name);
    lemma_unquoted(t);
    assert(has_at(q, 0, pattern(name))) by {
        reveal(has_at);
    }
    lemma_alternatives(q, name);
    let met = after(after(after(nothing_met())));
    assert(met.groups == 3 && !met.refers);
    lemma_kept(met.names, tree(name));
    lemma_agreed(name);
    let w = whole(value_classes(), more_classes(), name, Place::LastLineEnd, false);
    lemma_same(name);
    assert forall|s: Text, st: State| #[trigger]
        outcomes(tree(name), s, st) == outcomes(w, s, st) by {
        lemma_lean(tree(name), s, st);
        lemma_lean(w, s, st);
    }
}

/// The first outcome of the expression that `read_perl` reads holds, in one of its three
/// groups, the value of the key's last pair, and there is none where the key has no pair.
pub proof fn lemma_finds(name: Text, s: Text, pairs: Seq<(Text, Text)>)
    requires
        kv_plain(s),
        a_key(name),
        kv_read(s, '=') == Some(pairs),
    ensures
        read_perl(jv(), pattern(name), given_flags(), true) matches Some(p) && p.groups == 3 && ({
            let from = fresh(0, 3);
            let found = outcomes(p.tree, s, from);
            match last_of(pairs, name) {
                Some(v) => found.len() > 0 && holds_value(found[0], from, s, v),
                None => found.len() == 0,
            }
        }),
{
    lemma_reads(name);
    lemma_fits();
    reveal(is_place);
    lemma_found(
        value_classes(),
        more_classes(),
        name,
        Place::LastLineEnd,
        false,
        s,
        fresh(0, 3),
        pairs,
    );
}

} // verus!
