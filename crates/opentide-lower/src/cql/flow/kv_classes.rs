//! The classes that `kvParse()`'s expression writes, as the semantics reads a class,
//! with the defaults (`strings.rs`: `KEY`, `PLAIN`, `Pairs` and `kv_value`). They are
//! classes that [`super::kv_part::fits_more`] takes, so
//! [`super::kv_found::lemma_found`] is said of something.
//!
//! [`super::kv_text::lemma_reads`] says that `read_perl` reads the expression's text into these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Chars, Named, Part, among, holds, in_part, takes};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::kv_part::{More, fits_more};
#[cfg(verus_keep_ghost)]
use super::kv_regex::{Class, Classes, taken};

verus! {

/// One character of a class.
pub open spec fn item(c: char) -> Part {
    Part { of: Chars::Range(c, c), negated: false, case: Case::Exact }
}

/// `\s` as a part of a class: Perl's white space.
pub open spec fn blank() -> Part {
    Part { of: Chars::Of(Named::SpacePerl), negated: false, case: Case::Exact }
}

/// `[…]`, or with `negated` `[^…]`: some characters, with `spaced` also `\s`.
pub open spec fn class(chars: Seq<char>, spaced: bool, negated: bool) -> Class {
    let items = chars.map_values(|c: char| item(c));
    Class {
        parts: if spaced {
            seq![blank()] + items
        } else {
            items
        },
        negated,
    }
}

proof fn lemma_in(p: Part, c: char)
    requires
        !p.negated,
        p.case == Case::Exact,
    ensures
        in_part(p, c) == holds(p.of, c),
{
    if holds(p.of, c) {
        assert(opentide_semantics::pattern::alike(p.case, c, c));
    }
}

/// What such a class takes.
proof fn lemma_class(chars: Seq<char>, spaced: bool, negated: bool, c: char)
    ensures
        taken(class(chars, spaced, negated), c) == (negated != (chars.contains(c) || (spaced
            && among(Named::SpacePerl, c)))),
{
    let k = class(chars, spaced, negated);
    let parts = k.parts;
    let has = chars.contains(c) || (spaced && among(Named::SpacePerl, c));
    let some = exists|i: int| 0 <= i < parts.len() && in_part(#[trigger] parts[i], c);
    if has {
        if chars.contains(c) {
            let i = choose|i: int| 0 <= i < chars.len() && chars[i] == c;
            assert(parts[if spaced {
                i + 1
            } else {
                i
            }] == item(c));
            lemma_in(item(c), c);
        } else {
            assert(parts[0] == blank());
            lemma_in(blank(), c);
        }
        assert(some);
    }
    if some {
        let i = choose|i: int| 0 <= i < parts.len() && in_part(#[trigger] parts[i], c);
        if spaced && i == 0 {
            assert(parts[i] == blank());
            lemma_in(blank(), c);
        } else {
            let j = if spaced {
                i - 1
            } else {
                i
            };
            assert(parts[i] == item(chars[j]));
            lemma_in(item(chars[j]), c);
            assert(chars[j] == c);
        }
    }
}

/// What `\s` takes is a space or white space that the meaning's texts do not have.
proof fn lemma_blank(c: char)
    ensures
        among(Named::SpacePerl, c) ==> c == ' ' || super::super::stages::parsed::other_space(c),
{
    reveal(among);
    let n = c as u32;
    if among(Named::SpacePerl, c) && c != ' ' {
        assert('\t' as u32 == 9 && '\n' as u32 == 10 && '\u{0b}' as u32 == 11 && '\u{0c}' as u32
            == 12 && '\r' as u32 == 13 && ' ' as u32 == 32);
        assert(n != 32);
        assert(c == '\t' || c == '\n' || c == '\u{0b}' || c == '\u{0c}' || c == '\r');
    }
}

proof fn lemma_space()
    ensures
        among(Named::SpacePerl, ' '),
{
    reveal(among);
    assert(' ' as u32 == 32);
}

/// What, beside `\s`, ends a word of `part`: `,`, `=`, the quotes and `\`.
pub open spec fn word_ends() -> Seq<char> {
    seq![',', '=', '"', '\'', '\\']
}

/// What, beside `\s`, a value without quotes does not take: `word_ends`, brackets, `;` and `&`.
pub open spec fn plain_ends() -> Seq<char> {
    seq![',', '=', '"', '\'', '\\', '(', ')', '[', ']', '{', '}', '<', '>', ';', '&']
}

/// What, beside `\s`, a key without quotes does not take: `plain_ends` and `|`.
pub open spec fn key_ends() -> Seq<char> {
    seq![',', '=', '"', '\'', '\\', '(', ')', '[', ']', '{', '}', '<', '>', ';', '|', '&']
}

/// The classes of the expression's value, and of what may stand behind it.
pub open spec fn value_classes() -> Classes {
    Classes {
        double: class(seq!['"'], false, false),
        single: class(seq!['\''], false, false),
        not_double: class(seq!['"'], false, true),
        not_single: class(seq!['\''], false, true),
        plain: class(plain_ends(), true, true),
        equals: class(seq!['='], false, false),
        marks: class(seq!['.', ':', '!', '?'], false, false),
        ends: class(seq![','], true, false),
    }
}

/// The classes of `part` and of the key, beside those of the value.
pub open spec fn more_classes() -> More {
    More {
        word: class(word_ends(), true, true),
        key: class(key_ends(), true, true),
        key_double: class(seq!['"', '\\', '='], false, true),
        key_single: class(seq!['\'', '\\', '='], false, true),
        in_double: class(seq!['"', '\\'], false, true),
        in_single: class(seq!['\'', '\\'], false, true),
        space: class(seq![' '], false, false),
        exact: |c: char| class(seq![c], false, false),
    }
}

proof fn lemma_one_of(only: char, negated: bool, c: char)
    ensures
        taken(class(seq![only], false, negated), c) == (negated != (c == only)),
{
    lemma_class(seq![only], false, negated, c);
    assert(seq![only][0] == only);
    assert(seq![only].contains(c) == (c == only));
}

proof fn lemma_two(a: char, b: char, c: char)
    ensures
        taken(class(seq![a, b], false, true), c) == (c != a && c != b),
{
    lemma_class(seq![a, b], false, true, c);
    assert(seq![a, b][0] == a && seq![a, b][1] == b);
    assert(seq![a, b].contains(c) == (c == a || c == b));
}

/// The lowering's classes are such as the theorem takes.
pub proof fn lemma_fits()
    ensures
        fits_more(value_classes(), more_classes()),
{
    let k = value_classes();
    let m = more_classes();
    assert forall|c: char| #[trigger] taken(k.double, c) == (c == '"') by {
        lemma_one_of('"', false, c);
    }
    assert forall|c: char| #[trigger] taken(k.single, c) == (c == '\'') by {
        lemma_one_of('\'', false, c);
    }
    assert forall|c: char| #[trigger] taken(k.not_double, c) == (c != '"') by {
        lemma_one_of('"', true, c);
    }
    assert forall|c: char| #[trigger] taken(k.not_single, c) == (c != '\'') by {
        lemma_one_of('\'', true, c);
    }
    assert forall|c: char| #[trigger] taken(k.equals, c) == (c == '=') by {
        lemma_one_of('=', false, c);
    }
    assert forall|c: char| #[trigger] taken(m.space, c) == (c == ' ') by {
        lemma_one_of(' ', false, c);
    }
    assert forall|c: char, d: char| #[trigger] taken((m.exact)(c), d) == (d == c) by {
        lemma_one_of(c, false, d);
    }
    assert forall|c: char| #[trigger] taken(m.in_double, c) == (c != '"' && c != '\\') by {
        lemma_two('"', '\\', c);
    }
    assert forall|c: char| #[trigger] taken(m.in_single, c) == (c != '\'' && c != '\\') by {
        lemma_two('\'', '\\', c);
    }
    lemma_plain();
    lemma_marks();
    lemma_ends();
    lemma_words();
    lemma_keys();
}

proof fn lemma_plain()
    ensures
        ({
            let k = value_classes();
            &&& forall|c: char|
                super::super::stages::parsed::kv_bare(c, '=')
                    && !super::super::stages::parsed::other_space(c) ==> #[trigger] taken(
                    k.plain,
                    c,
                )
            &&& !taken(k.plain, ' ') && !taken(k.plain, ',') && !taken(k.plain, '=')
            &&& !taken(k.plain, '"') && !taken(k.plain, '\'')
        }),
{
    lemma_space();
    let k = value_classes();
    let all = plain_ends();
    assert forall|c: char|
        super::super::stages::parsed::kv_bare(c, '=') && !super::super::stages::parsed::other_space(
            c,
        ) implies #[trigger] taken(k.plain, c) by {
        lemma_class(all, true, true, c);
        assert(!all.contains(c));
        lemma_blank(c);
        assert(!among(Named::SpacePerl, c));
    }
    lemma_class(all, true, true, ' ');
    lemma_class(all, true, true, ',');
    lemma_class(all, true, true, '=');
    lemma_class(all, true, true, '"');
    lemma_class(all, true, true, '\'');
    assert(all[0] == ',' && all[1] == '=' && all[2] == '"' && all[3] == '\'');
}

proof fn lemma_words()
    ensures
        ({
            let m = more_classes();
            &&& forall|c: char|
                super::kv_part::in_word(c) && !super::super::stages::parsed::other_space(c)
                    ==> #[trigger] taken(m.word, c)
            &&& !taken(m.word, ' ') && !taken(m.word, ',') && !taken(m.word, '=')
            &&& !taken(m.word, '"') && !taken(m.word, '\'')
        }),
{
    lemma_space();
    let m = more_classes();
    let all = word_ends();
    assert forall|c: char|
        super::kv_part::in_word(c) && !super::super::stages::parsed::other_space(
            c,
        ) implies #[trigger] taken(m.word, c) by {
        lemma_class(all, true, true, c);
        assert(!all.contains(c));
        lemma_blank(c);
        assert(!among(Named::SpacePerl, c));
    }
    lemma_class(all, true, true, ' ');
    lemma_class(all, true, true, ',');
    lemma_class(all, true, true, '=');
    lemma_class(all, true, true, '"');
    lemma_class(all, true, true, '\'');
    assert(all[0] == ',' && all[1] == '=' && all[2] == '"' && all[3] == '\'');
}

proof fn lemma_keys()
    ensures
        ({
            let m = more_classes();
            &&& forall|c: char|
                super::super::stages::parsed::kv_key(c) ==> #[trigger] taken(m.key, c)
            &&& !taken(m.key, ' ') && !taken(m.key, ',') && !taken(m.key, '=')
            &&& !taken(m.key, '"') && !taken(m.key, '\'')
        }),
{
    lemma_space();
    let m = more_classes();
    let all = key_ends();
    assert forall|c: char| super::super::stages::parsed::kv_key(c) implies #[trigger] taken(
        m.key,
        c,
    ) by {
        lemma_class(all, true, true, c);
        assert(!all.contains(c));
        reveal(among);
        assert(!among(Named::SpacePerl, c));
    }
    lemma_class(all, true, true, ' ');
    lemma_class(all, true, true, ',');
    lemma_class(all, true, true, '=');
    lemma_class(all, true, true, '"');
    lemma_class(all, true, true, '\'');
    assert(all[0] == ',' && all[1] == '=' && all[2] == '"' && all[3] == '\'');
}

proof fn lemma_marks()
    ensures
        forall|c: char|
            (('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9')) ==> !#[trigger] taken(
                value_classes().marks,
                c,
            ),
{
    let all = seq!['.', ':', '!', '?'];
    assert forall|c: char|
        (('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9')) implies !#[trigger] taken(
        value_classes().marks,
        c,
    ) by {
        lemma_class(all, false, false, c);
        assert(!all.contains(c));
    }
}

proof fn lemma_ends()
    ensures
        forall|c: char|
            !super::super::stages::parsed::other_space(c) ==> #[trigger] taken(
                value_classes().ends,
                c,
            ) == super::kv_part::is_sep(c),
        taken(value_classes().ends, ' '),
        taken(value_classes().ends, ','),
{
    lemma_space();
    let all = seq![','];
    assert(all[0] == ',');
    assert forall|c: char| !super::super::stages::parsed::other_space(c) implies #[trigger] taken(
        value_classes().ends,
        c,
    ) == super::kv_part::is_sep(c) by {
        lemma_class(all, true, false, c);
        lemma_blank(c);
        assert(all.contains(c) == (c == ','));
    }
    lemma_class(all, true, false, ' ');
    lemma_class(all, true, false, ',');
}

} // verus!
