//! The text of a bit other than a token is read as its tree.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// No escaped text starts so, nor such a pattern.
pub(super) proof fn lemma_starts_well(t: Text, rest: Text)
    requires
        starts_well(rest),
    ensures
        starts_well(escaped(t) + rest),
{
    if t.len() == 0 {
        assert(escaped(t) + rest =~= rest);
    } else {
        assert((escaped(t) + rest)[0] == sign_of(t[0])[0]);
    }
}

pub(super) proof fn lemma_body_starts_well(bits: Seq<Bit>, closed: bool)
    ensures
        starts_well(body(bits, closed)),
    decreases bits.len(),
{
    if bits.len() > 0 {
        lemma_body_starts_well(bits.skip(1), closed);
        if let Bit::Letters(t) = bits[0] {
            lemma_starts_well(t, body(bits.skip(1), closed));
        }
    }
}

/// `\Q` stands nowhere in an escaped text, whatever its letters are.
proof fn lemma_escaped_read(t: Text, rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, escaped(t) + rest, false) == Some(entries(escaped(t) + rest)),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(escaped(t) + rest =~= rest);
    } else {
        let more = escaped(t.skip(1)) + rest;
        let whole = escaped(t) + rest;
        let c = t[0];
        lemma_escaped_read(t.skip(1), rest);
        if is_sign(c) {
            assert(whole[0] == '\\' && whole[1] == c);
            assert(whole.skip(2) =~= more);
            assert(entries(whole) =~= seq![('\\', false), (c, false)] + entries(more));
        } else {
            assert(whole[0] == c);
            assert(whole.skip(1) =~= more);
            assert(entries(whole) =~= seq![(c, false)] + entries(more));
        }
    }
}

/// A `\` before a letter that is neither `Q` nor `E` is kept with it.
pub(super) proof fn lemma_unquoted_escape(c: char, rest: Text)
    requires
        c != 'Q',
        c != 'E',
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, seq!['\\', c] + rest, false) == Some(
            entries(seq!['\\', c] + rest),
        ),
{
    let whole = seq!['\\', c] + rest;
    assert(whole[0] == '\\' && whole[1] == c);
    assert(whole.skip(2) =~= rest);
    assert(entries(whole) =~= seq![('\\', false), (c, false)] + entries(rest));
}

/// Nor does a real's, which has one.
proof fn lemma_real_text_read(rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, wrapped(real_inside()) + rest, false) == Some(
            entries(wrapped(real_inside()) + rest),
        ),
{
    let d = Dialect::Kusto;
    let head = wrapped(real_inside());
    reveal_with_fuel(word_text, 4);
    let front = seq!['(', '(', '?', ':'] + sign_text() + seq!['(', '?', ':'] + hex_text() + seq![
        '|',
    ] + seq!['(', '?', ':', '[', '0', '-', '9', ']', '*'];
    let end = head.skip(front.len() + 2int);
    assert(head =~= front + (seq!['\\', '.'] + end));
    assert forall|i: int| 0 <= i < end.len() implies end[i] != '\\' by {}
    assert forall|i: int| 0 <= i < front.len() implies front[i] != '\\' by {}
    let tail = end + rest;
    lemma_unquoted_head(d, end, rest);
    assert(entries(end) + entries(rest) =~= entries(tail));
    lemma_unquoted_escape('.', tail);
    let more = seq!['\\', '.'] + tail;
    lemma_unquoted_head(d, front, more);
    assert(entries(front) + entries(more) =~= entries(front + more));
    assert(front + more =~= head + rest);
}

/// Nor does a guid's pattern, which has two `\`.
proof fn lemma_guid_text_read(rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, wrapped(guid_inside()) + rest, false) == Some(
            entries(wrapped(guid_inside()) + rest),
        ),
{
    let d = Dialect::Kusto;
    let head = wrapped(guid_inside());
    // From the back: a text, a `\` and its sign, a text.
    let last = seq!['?', ')', ')'] + rest;
    lemma_unquoted_head(d, seq!['?', ')', ')'], rest);
    assert(entries(seq!['?', ')', ')']) + entries(rest) =~= entries(last));
    lemma_unquoted_escape('}', last);
    let back = seq!['\\', '}'] + last;
    let run = seq![
        '?',
        '[',
        '-',
        '0',
        '-',
        '9',
        'A',
        '-',
        'F',
        'a',
        '-',
        'f',
        ']',
        '{',
        '3',
        '2',
        ',',
        '}',
    ];
    lemma_unquoted_head(d, run, back);
    assert(entries(run) + entries(back) =~= entries(run + back));
    lemma_unquoted_escape('{', run + back);
    let front = seq!['\\', '{'] + (run + back);
    let open = seq!['(', '(', '?', ':'];
    lemma_unquoted_head(d, open, front);
    assert(entries(open) + entries(front) =~= entries(open + front));
    assert(open + front =~= head + rest);
}

proof fn lemma_bool_text_read(rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, wrapped(bool_inside()) + rest, false) == Some(
            entries(wrapped(bool_inside()) + rest),
        ),
{
    let d = Dialect::Kusto;
    let head = wrapped(bool_inside());
    reveal_with_fuel(word_text, 6);
    assert forall|i: int| 0 <= i < head.len() implies head[i] != '\\' by {}
    lemma_unquoted_head(d, head, rest);
    assert(entries(head) + entries(rest) =~= entries(head + rest));
}

proof fn lemma_blank_text_read(rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, bit_text(Bit::Blank) + rest, false) == Some(
            entries(bit_text(Bit::Blank) + rest),
        ),
{
    let d = Dialect::Kusto;
    let head = bit_text(Bit::Blank);
    let tail = seq!['*'] + rest;
    lemma_unquoted_head(d, seq!['*'], rest);
    assert(entries(seq!['*']) + entries(rest) =~= entries(tail));
    lemma_unquoted_escape('s', tail);
    assert(seq!['\\', 's'] + tail =~= head + rest);
}

proof fn lemma_gap_text_read(rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, bit_text(Bit::Gap(false)) + rest, false) == Some(
            entries(bit_text(Bit::Gap(false)) + rest),
        ),
{
    let d = Dialect::Kusto;
    let head = bit_text(Bit::Gap(false));
    let tail = seq!['*', '?'] + rest;
    lemma_unquoted_head(d, seq!['*', '?'], rest);
    assert(entries(seq!['*', '?']) + entries(rest) =~= entries(tail));
    lemma_unquoted_escape('s', tail);
    assert(seq!['\\', 's'] + tail =~= head + rest);
}

proof fn lemma_but_space_text_read(rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, bit_text(Bit::Gap(true)) + rest, false) == Some(
            entries(bit_text(Bit::Gap(true)) + rest),
        ),
{
    let d = Dialect::Kusto;
    let head = bit_text(Bit::Gap(true));
    let tail = seq![' ', ']', '*', '?'] + rest;
    lemma_unquoted_head(d, seq![' ', ']', '*', '?'], rest);
    assert(entries(seq![' ', ']', '*', '?']) + entries(rest) =~= entries(tail));
    lemma_unquoted_escape('S', tail);
    let more = seq!['\\', 'S'] + tail;
    lemma_unquoted_head(d, seq!['[', '^'], more);
    assert(entries(seq!['[', '^']) + entries(more) =~= entries(seq!['[', '^'] + more));
    assert(seq!['[', '^'] + more =~= head + rest);
}

/// What a bit other than a text is written as holds no `\Q`.
proof fn lemma_bit_read(bit: Bit, rest: Text)
    requires
        !(bit is Letters),
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, bit_text(bit) + rest, false) == Some(
            entries(bit_text(bit) + rest),
        ),
{
    let d = Dialect::Kusto;
    let head = bit_text(bit);
    match bit {
        Bit::Blank => {
            lemma_blank_text_read(rest);
        },
        Bit::Gap(false) => {
            lemma_gap_text_read(rest);
        },
        Bit::Gap(true) => {
            lemma_but_space_text_read(rest);
        },
        Bit::Token(Kind::Guid) => {
            lemma_guid_text_read(rest);
        },
        Bit::Token(Kind::Real) => {
            lemma_real_text_read(rest);
        },
        Bit::Token(Kind::Bool) => {
            lemma_bool_text_read(rest);
        },
        _ => {
            assert forall|i: int| 0 <= i < head.len() implies head[i] != '\\' by {}
            lemma_unquoted_head(d, head, rest);
            assert(entries(head) + entries(rest) =~= entries(head + rest));
        },
    }
}

pub(super) proof fn lemma_body_read(bits: Seq<Bit>, closed: bool)
    ensures
        unquoted(Dialect::Kusto, body(bits, closed), false) == Some(entries(body(bits, closed))),
    decreases bits.len(),
{
    let none = Seq::<char>::empty();
    assert(entries(none) =~= Seq::empty());
    assert(unquoted(Dialect::Kusto, none, false) == Some(entries(none)));
    if bits.len() == 0 {
        if closed {
            lemma_unquoted_head(Dialect::Kusto, seq!['$'], none);
            assert(seq!['$'] + none =~= seq!['$']);
            assert(entries(seq!['$']) + entries(none) =~= entries(seq!['$']));
        }
    } else {
        let rest = body(bits.skip(1), closed);
        lemma_body_read(bits.skip(1), closed);
        match bits[0] {
            Bit::Letters(t) => {
                lemma_escaped_read(t, rest);
            },
            _ => {
                lemma_bit_read(bits[0], rest);
            },
        }
    }
}

/// The flags behind `(?s)`.
pub open spec fn all_lines() -> Flags {
    Flags { case: Case::Exact, dot: true, lines: false, spaced: false, swapped: false }
}

/// Whether this text stands from a place to the end of a pattern.
pub open spec fn ends_in(p: Quoted, i: nat, t: Text) -> bool {
    &&& p.len() == i + t.len()
    &&& forall|k: int| 0 <= k < t.len() ==> p[i + k] == (#[trigger] t[k], false)
}

/// What stands behind the first characters of it.
pub(super) proof fn lemma_behind(p: Quoted, i: nat, head: Text, rest: Text)
    requires
        ends_in(p, i, head + rest),
    ensures
        ends_in(p, i + head.len(), rest),
        forall|k: int| 0 <= k < head.len() ==> p[i + k] == (#[trigger] head[k], false),
{
    let whole = head + rest;
    assert forall|k: int| 0 <= k < rest.len() implies p[i + head.len() + k] == (#[trigger]
        rest[k],
        false,
    ) by {
        assert(whole[head.len() + k] == rest[k]);
    }
    assert forall|k: int| 0 <= k < head.len() implies p[i + k] == (#[trigger] head[k], false) by {
        assert(whole[k] == head[k]);
    }
}

/// An item that nothing repeats, and the row behind it.
pub(super) proof fn lemma_then_plain(p: Quoted, i: nat, f: Flags, met: Met, t: Tree, rest: Text)
    requires
        f == all_lines(),
        ends_in(p, i, rest),
        starts_well(rest),
    ensures
        then(Dialect::Kusto, p, i, f, met, t) == match row(Dialect::Kusto, p, i, f, met, false) {
            Some((rest, k, f, met)) => Some((before(t, rest), k, f, met)),
            None => None,
        },
{
    then_is(Dialect::Kusto, p, i, f, met, t);
    if rest.len() > 0 {
        assert(p[(i + 0) as int] == (rest[0], false));
    }
    assert(sign(p, i) is None);
    assert(passed(Dialect::Kusto, p, i, f) == Some(i));
}

/// The item itself, with its `\` or without one.
proof fn lemma_sign_item(p: Quoted, i: nat, met: Met, c: char)
    requires
        i + sign_of(c).len() <= p.len(),
        forall|k: int| 0 <= k < sign_of(c).len() ==> p[i + k] == (#[trigger] sign_of(c)[k], false),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some(
            (one(c, Case::Exact), i + sign_of(c).len(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = sign_of(c);
    let j = i + head.len();
    let t = one(c, Case::Exact);
    reveal(among);
    assert(p[(i + 0) as int] == (head[0], false));
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    if is_sign(c) {
        assert(p[(i + 1) as int] == (head[1], false));
        assert(at(p, i) == Some('\\'));
        assert(at(p, i + 1) == Some(c));
        assert(set_escape(d, p, i + 1, f) == Some(None::<(Part, nat)>));
        assert(place_escape(d, p, i + 1) is None);
        assert(reference(d, p, i + 1, met) == Some(None::<(nat, nat)>));
        assert(character(d, p, i + 1, false) == Some((c, j)));
        assert(escape(d, p, i + 1, f, met) == Some((t, j, met)));
    } else {
        assert(at(p, i) == Some(c));
        assert(item(d, p, i, f, met) == Some((t, j, met)));
    }
}

/// A character of an escaped text is read as itself.
pub(super) proof fn lemma_sign_read(p: Quoted, i: nat, met: Met, c: char, rest: Text, first: bool)
    requires
        ends_in(p, i, sign_of(c) + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + sign_of(c).len(),
            all_lines(),
            met,
            false,
        ) {
            Some((rest, k, f, met)) => Some((before(one(c, Case::Exact), rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = sign_of(c);
    let j = i + head.len();
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    let t = one(c, Case::Exact);
    lemma_sign_item(p, i, met, c);
    assert(part(d, p, i, f, met) == Some((t, j, met)));
    lemma_then_plain(p, j, f, met, t, rest);
}

/// `.*?` is read as such.
pub(super) proof fn lemma_any_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['.', '*', '?'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 3,
            all_lines(),
            met,
            false,
        ) {
            Some((rest, k, f, met)) => Some((before(any_lazy(), rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['.', '*', '?'];
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 2) as int] == (head[2], false));
    if rest.len() > 0 {
        assert(p[(i + 3 + 0) as int] == (rest[0], false));
    }
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    let t = Tree::One(Seq::empty(), true);
    assert(passed(d, p, i, f) == Some(i));
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(part(d, p, i, f, met) == Some((t, i + 1, met)));
    then_is(d, p, i + 1, f, met, t);
    assert(sign(p, i + 1) == Some((0nat, None::<nat>, false, i + 2)));
    assert(repeated(d, p, i + 1, f, t) == Some((any_lazy(), i + 3)));
}

/// What was met behind a group more.
pub open spec fn one_met(met: Met) -> Met {
    Met { groups: met.groups + 1, closed: met.closed.push(met.groups + 1), ..met }
}

/// `(.*?)` is read as such.
pub(super) proof fn lemma_held_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['(', '.', '*', '?', ')'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 5,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(held_any(Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['(', '.', '*', '?', ')'];
    let within = Met { groups: met.groups + 1, ..met };
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 4) as int] == (head[4], false));
    let tail = seq![')'] + rest;
    assert(head + rest =~= seq!['('] + (seq!['.', '*', '?'] + tail));
    lemma_behind(p, i, seq!['('], seq!['.', '*', '?'] + tail);
    lemma_any_read(p, i + 1, within, tail, true);
    row_is(d, p, i + 4, f, within, false);
    assert(passed(d, p, i + 4, f) == Some(i + 4));
    alternatives_is(d, p, i + 1, f, within);
    enclosed_is(d, p, i + 1, f, within);
    let inner = before(any_lazy(), Tree::Empty);
    assert(enclosed(d, p, i + 1, f, within) == Some((inner, i + 5, within)));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
    let t = held_any(Some(met.groups + 1));
    assert(part(d, p, i, f, met) == Some((t, i + 5, one_met(met))));
    lemma_then_plain(p, i + 5, f, one_met(met), t, rest);
}

/// `[^ ]` is read as such.
proof fn lemma_class_read(p: Quoted, i: nat, met: Met)
    requires
        i + 4 <= p.len(),
        p[(i + 0) as int] == ('[', false),
        p[(i + 1) as int] == ('^', false),
        p[(i + 2) as int] == (' ', false),
        p[(i + 3) as int] == (']', false),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some((no_space(), i + 4, met)),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let part_of = Part { of: Chars::Range(' ', ' '), negated: false, case: Case::Exact };
    assert(member(d, p, i + 2, f) == Some((Member::Is(' '), i + 3)));
    assert(piece(d, p, i + 2, f) == Some((part_of, i + 3)));
    assert(pieces(d, p, i + 3, f, false) == Some((Seq::<Part>::empty(), false, i + 4)));
    assert(!stray_hyphen(p, i + 2, true));
    assert(pieces(d, p, i + 2, f, true) matches Some((parts, posix, k)) && parts =~= seq![part_of]
        && !posix && k == i + 4);
    assert(class(d, p, i + 1, f) == Some((no_space(), i + 4)));
    part_is(d, p, i, f, met);
}

/// `(.*?[^ ])` is read as such.
pub(super) proof fn lemma_ends_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['(', '.', '*', '?', '[', '^', ' ', ']', ')'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 9,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(group_tree(Must::EndsSolid, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['(', '.', '*', '?', '[', '^', ' ', ']', ')'];
    let within = Met { groups: met.groups + 1, ..met };
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 4) as int] == (head[4], false));
    assert(p[(i + 5) as int] == (head[5], false));
    assert(p[(i + 6) as int] == (head[6], false));
    assert(p[(i + 7) as int] == (head[7], false));
    assert(p[(i + 8) as int] == (head[8], false));
    let tail = seq!['[', '^', ' ', ']', ')'] + rest;
    assert(head + rest =~= seq!['('] + (seq!['.', '*', '?'] + tail));
    lemma_behind(p, i, seq!['('], seq!['.', '*', '?'] + tail);
    lemma_any_read(p, i + 1, within, tail, true);
    // `[^ ]` and the end of the group.
    lemma_class_read(p, i + 4, within);
    row_is(d, p, i + 8, f, within, false);
    assert(passed(d, p, i + 8, f) == Some(i + 8));
    row_is(d, p, i + 4, f, within, false);
    assert(passed(d, p, i + 4, f) == Some(i + 4));
    then_is(d, p, i + 8, f, within, no_space());
    assert(sign(p, i + 8) is None);
    assert(repeated(d, p, i + 8, f, no_space()) == Some((no_space(), i + 8)));
    let last = before(no_space(), Tree::Empty);
    assert(row(d, p, i + 4, f, within, false) == Some((last, i + 8, f, within)));
    // The group.
    alternatives_is(d, p, i + 1, f, within);
    enclosed_is(d, p, i + 1, f, within);
    assert(enclosed(d, p, i + 1, f, within) == Some((to_solid(), i + 9, within)));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
    let t = group_tree(Must::EndsSolid, Some(met.groups + 1));
    assert(part(d, p, i, f, met) == Some((t, i + 9, one_met(met))));
    lemma_then_plain(p, i + 9, f, one_met(met), t, rest);
}

/// `( *[^ ].*?)` is read as such.
pub(super) proof fn lemma_solid_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['(', ' ', '*', '[', '^', ' ', ']', '.', '*', '?', ')'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 11,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(group_tree(Must::HasSolid, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['(', ' ', '*', '[', '^', ' ', ']', '.', '*', '?', ')'];
    let within = Met { groups: met.groups + 1, ..met };
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 2) as int] == (head[2], false));
    assert(p[(i + 3) as int] == (head[3], false));
    assert(p[(i + 4) as int] == (head[4], false));
    assert(p[(i + 5) as int] == (head[5], false));
    assert(p[(i + 6) as int] == (head[6], false));
    assert(p[(i + 7) as int] == (head[7], false));
    assert(p[(i + 10) as int] == (head[10], false));
    let tail = seq![')'] + rest;
    assert(head + rest =~= seq!['(', ' ', '*', '[', '^', ' ', ']'] + (seq!['.', '*', '?'] + tail));
    lemma_behind(p, i, seq!['(', ' ', '*', '[', '^', ' ', ']'], seq!['.', '*', '?'] + tail);
    // `.*?` and the end of the group.
    lemma_any_read(p, i + 7, within, tail, false);
    row_is(d, p, i + 10, f, within, false);
    assert(passed(d, p, i + 10, f) == Some(i + 10));
    let any = before(any_lazy(), Tree::Empty);
    assert(row(d, p, i + 7, f, within, false) == Some((any, i + 10, f, within)));
    // `[^ ]`.
    lemma_class_read(p, i + 3, within);
    row_is(d, p, i + 3, f, within, false);
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(passed(d, p, i + 7, f) == Some(i + 7));
    then_is(d, p, i + 7, f, within, no_space());
    assert(sign(p, i + 7) is None);
    assert(repeated(d, p, i + 7, f, no_space()) == Some((no_space(), i + 7)));
    assert(row(d, p, i + 3, f, within, false) == Some((behind_spaces(), i + 10, f, within)));
    // ` *`.
    let space = one(' ', Case::Exact);
    row_is(d, p, i + 1, f, within, true);
    part_is(d, p, i + 1, f, within);
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    assert(part(d, p, i + 1, f, within) == Some((space, i + 2, within)));
    assert(passed(d, p, i + 2, f) == Some(i + 2));
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    then_is(d, p, i + 2, f, within, space);
    assert(sign(p, i + 2) == Some((0nat, None::<nat>, false, i + 3)));
    assert(repeated(d, p, i + 2, f, space) == Some((spaces(), i + 3)));
    let inner = before(spaces(), behind_spaces());
    assert(row(d, p, i + 1, f, within, true) == Some((inner, i + 10, f, within)));
    // The group.
    alternatives_is(d, p, i + 1, f, within);
    enclosed_is(d, p, i + 1, f, within);
    assert(enclosed(d, p, i + 1, f, within) == Some((inner, i + 11, within)));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
    let t = group_tree(Must::HasSolid, Some(met.groups + 1));
    assert(part(d, p, i, f, met) == Some((t, i + 11, one_met(met))));
    lemma_then_plain(p, i + 11, f, one_met(met), t, rest);
}

/// `\s` is read as such.
proof fn lemma_white_escape(p: Quoted, i: nat, met: Met)
    requires
        i + 2 <= p.len(),
        p[(i + 0) as int] == ('\\', false),
        p[(i + 1) as int] == ('s', false),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some((white_one(), i + 2, met)),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    assert(at(p, i) == Some('\\'));
    assert(at(p, i + 1) == Some('s'));
    assert(set_escape(d, p, i + 1, f) == Some(Some((set(Named::UnicodeSpace, false), i + 2))));
    assert(item(d, p, i, f, met) == Some((white_one(), i + 2, met)));
    part_is(d, p, i, f, met);
}

/// `\s*` is read as such.
pub(super) proof fn lemma_blank_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['\\', 's', '*'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 3,
            all_lines(),
            met,
            false,
        ) {
            Some((rest, k, f, met)) => Some((before(blank_tree(), rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['\\', 's', '*'];
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 2) as int] == (head[2], false));
    if rest.len() > 0 {
        assert(p[(i + 3 + 0) as int] == (rest[0], false));
    }
    lemma_white_escape(p, i, met);
    row_is(d, p, i, f, met, first);
    assert(passed(d, p, i, f) == Some(i));
    then_is(d, p, i + 2, f, met, white_one());
    assert(passed(d, p, i + 2, f) == Some(i + 2));
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(sign(p, i + 2) == Some((0nat, None::<nat>, false, i + 3)));
    assert(repeated(d, p, i + 2, f, white_one()) == Some((blank_tree(), i + 3)));
}

/// `\s*?` is read as such.
pub(super) proof fn lemma_gap_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['\\', 's', '*', '?'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 4,
            all_lines(),
            met,
            false,
        ) {
            Some((rest, k, f, met)) => Some((before(gap_tree(false), rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['\\', 's', '*', '?'];
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 2) as int] == (head[2], false));
    assert(p[(i + 3) as int] == (head[3], false));
    if rest.len() > 0 {
        assert(p[(i + 4 + 0) as int] == (rest[0], false));
    }
    lemma_white_escape(p, i, met);
    row_is(d, p, i, f, met, first);
    assert(passed(d, p, i, f) == Some(i));
    then_is(d, p, i + 2, f, met, white_one());
    assert(passed(d, p, i + 2, f) == Some(i + 2));
    assert(passed(d, p, i + 4, f) == Some(i + 4));
    assert(sign(p, i + 2) == Some((0nat, None::<nat>, false, i + 3)));
    assert(repeated(d, p, i + 2, f, white_one()) == Some((gap_tree(false), i + 4)));
}

/// `[^\S ]*?` is read as such.
pub(super) proof fn lemma_but_space_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['[', '^', '\\', 'S', ' ', ']', '*', '?'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 8,
            all_lines(),
            met,
            false,
        ) {
            Some((rest, k, f, met)) => Some((before(gap_tree(true), rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['[', '^', '\\', 'S', ' ', ']', '*', '?'];
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 2) as int] == (head[2], false));
    assert(p[(i + 3) as int] == (head[3], false));
    assert(p[(i + 4) as int] == (head[4], false));
    assert(p[(i + 5) as int] == (head[5], false));
    assert(p[(i + 6) as int] == (head[6], false));
    assert(p[(i + 7) as int] == (head[7], false));
    if rest.len() > 0 {
        assert(p[(i + 8 + 0) as int] == (rest[0], false));
    }
    let white = set(Named::UnicodeSpace, true);
    let space = range(' ', ' ');
    assert(set_escape(d, p, i + 3, f) == Some(Some((white, i + 4))));
    assert(member(d, p, i + 2, f) == Some((Member::Part(white), i + 4)));
    assert(piece(d, p, i + 2, f) == Some((white, i + 4)));
    assert(member(d, p, i + 4, f) == Some((Member::Is(' '), i + 5)));
    assert(piece(d, p, i + 4, f) == Some((space, i + 5)));
    assert(pieces(d, p, i + 5, f, false) == Some((Seq::<Part>::empty(), false, i + 6)));
    assert(!stray_hyphen(p, i + 4, false));
    assert(pieces(d, p, i + 4, f, false) matches Some((parts, posix, k)) && parts =~= seq![space]
        && !posix && k == i + 6);
    assert(!stray_hyphen(p, i + 2, true));
    assert(pieces(d, p, i + 2, f, true) matches Some((parts, posix, k)) && parts =~= seq![
        white,
        space,
    ] && !posix && k == i + 6);
    assert(class(d, p, i + 1, f) == Some((white_but_space(), i + 6)));
    part_is(d, p, i, f, met);
    assert(part(d, p, i, f, met) == Some((white_but_space(), i + 6, met)));
    row_is(d, p, i, f, met, first);
    assert(passed(d, p, i, f) == Some(i));
    then_is(d, p, i + 6, f, met, white_but_space());
    assert(passed(d, p, i + 6, f) == Some(i + 6));
    assert(passed(d, p, i + 8, f) == Some(i + 8));
    assert(sign(p, i + 6) == Some((0nat, None::<nat>, false, i + 7)));
    assert(repeated(d, p, i + 6, f, white_but_space()) == Some((gap_tree(true), i + 8)));
}

} // verus!
