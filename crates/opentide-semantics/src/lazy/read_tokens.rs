//! The text of a token is read as its tree.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// The characters of a text stand in a pattern from a place on.
pub open spec fn stands_in(p: Quoted, i: nat, t: Text) -> bool {
    &&& i + t.len() <= p.len()
    &&& forall|k: int| 0 <= k < t.len() ==> p[i + k] == (#[trigger] t[k], false)
}

/// Those of two texts in a row, of each.
pub(super) proof fn lemma_stands(p: Quoted, i: nat, a: Text, b: Text)
    requires
        stands_in(p, i, a + b),
    ensures
        stands_in(p, i, a),
        stands_in(p, i + a.len(), b),
{
    let whole = a + b;
    assert forall|k: int| 0 <= k < a.len() implies p[i + k] == (#[trigger] a[k], false) by {
        assert(whole[k] == a[k]);
    }
    assert forall|k: int| 0 <= k < b.len() implies p[i + a.len() + k] == (#[trigger]
        b[k],
        false,
    ) by {
        assert(whole[a.len() + k] == b[k]);
    }
}

/// `[-+]?` is read as such, a `(` or a `[` behind it.
pub(super) proof fn lemma_sign_part(p: Quoted, i: nat, met: Met, f: Flags)
    requires
        f.case == Case::Exact,
        !f.spaced,
        !f.swapped,
        stands_in(p, i, sign_text()),
        at(p, i + 5) == Some('(') || at(p, i + 5) == Some('['),
    ensures
        part(Dialect::Kusto, p, i, f, met) == Some((Tree::One(sign_class(), false), i + 4, met)),
        repeated(Dialect::Kusto, p, i + 4, f, Tree::One(sign_class(), false)) == Some(
            (maybe_sign(), i + 5),
        ),
{
    let d = Dialect::Kusto;
    let t = sign_text();
    assert(p[(i + 0) as int] == (t[0], false));
    assert(p[(i + 1) as int] == (t[1], false));
    assert(p[(i + 2) as int] == (t[2], false));
    assert(p[(i + 3) as int] == (t[3], false));
    assert(p[(i + 4) as int] == (t[4], false));
    let minus = range('-', '-');
    let plus = range('+', '+');
    assert(member(d, p, i + 1, f) == Some((Member::Is('-'), i + 2)));
    assert(piece(d, p, i + 1, f) == Some((minus, i + 2)));
    assert(member(d, p, i + 2, f) == Some((Member::Is('+'), i + 3)));
    assert(piece(d, p, i + 2, f) == Some((plus, i + 3)));
    assert(pieces(d, p, i + 3, f, false) == Some((Seq::<Part>::empty(), false, i + 4)));
    assert(!stray_hyphen(p, i + 2, false));
    assert(pieces(d, p, i + 2, f, false) matches Some((parts, posix, k)) && parts =~= seq![plus]
        && !posix && k == i + 4);
    assert(!stray_hyphen(p, i + 1, true));
    assert(pieces(d, p, i + 1, f, true) matches Some((parts, posix, k)) && parts =~= sign_class()
        && !posix && k == i + 4);
    assert(class(d, p, i + 1, f) == Some((Tree::One(sign_class(), false), i + 4)));
    part_is(d, p, i, f, met);
    assert(passed(d, p, i + 4, f) == Some(i + 4));
    assert(passed(d, p, i + 5, f) == Some(i + 5));
    assert(sign(p, i + 4) == Some((0nat, Some(1nat), false, i + 5)));
}

/// `0[xX][0-9a-fA-F]*`, up to the `|`.
proof fn lemma_hex_row_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, hex_text()),
        at(p, i + 17) == Some('|'),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, true) == Some(
            (hex_row(), i + 17, all_lines(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let t = hex_text();
    assert(p[(i + 0) as int] == (t[0], false));
    assert(p[(i + 1) as int] == (t[1], false));
    assert(p[(i + 2) as int] == (t[2], false));
    assert(p[(i + 3) as int] == (t[3], false));
    assert(p[(i + 4) as int] == (t[4], false));
    assert(p[(i + 5) as int] == (t[5], false));
    assert(p[(i + 6) as int] == (t[6], false));
    assert(p[(i + 7) as int] == (t[7], false));
    assert(p[(i + 8) as int] == (t[8], false));
    assert(p[(i + 9) as int] == (t[9], false));
    assert(p[(i + 10) as int] == (t[10], false));
    assert(p[(i + 11) as int] == (t[11], false));
    assert(p[(i + 12) as int] == (t[12], false));
    assert(p[(i + 13) as int] == (t[13], false));
    assert(p[(i + 14) as int] == (t[14], false));
    assert(p[(i + 15) as int] == (t[15], false));
    assert(p[(i + 16) as int] == (t[16], false));
    let zero = one('0', Case::Exact);
    let x_one = Tree::One(x_class(), false);
    let hex_one = Tree::One(hex_class(), false);
    // The classes.
    lemma_pair_read(p, i + 1, met, 'x', 'X', all_lines());
    assert(x_class() =~= pair_class('x', 'X'));
    lemma_hex_class(p, i + 5, met, all_lines());
    // From the last item back.
    row_is(d, p, i + 17, f, met, false);
    assert(passed(d, p, i + 17, f) == Some(i + 17));
    then_is(d, p, i + 16, f, met, hex_one);
    assert(passed(d, p, i + 16, f) == Some(i + 16));
    assert(sign(p, i + 16) == Some((0nat, None::<nat>, false, i + 17)));
    assert(repeated(d, p, i + 16, f, hex_one) == Some((hex_digits(), i + 17)));
    row_is(d, p, i + 5, f, met, false);
    assert(passed(d, p, i + 5, f) == Some(i + 5));
    assert(row(d, p, i + 5, f, met, false) == Some(
        (before(hex_digits(), Tree::Empty), i + 17, f, met),
    ));
    then_is(d, p, i + 5, f, met, x_one);
    assert(sign(p, i + 5) is None);
    assert(repeated(d, p, i + 5, f, x_one) == Some((x_one, i + 5)));
    row_is(d, p, i + 1, f, met, false);
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    row_is(d, p, i, f, met, true);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(part(d, p, i, f, met) == Some((zero, i + 1, met)));
    then_is(d, p, i + 1, f, met, zero);
    assert(sign(p, i + 1) is None);
    assert(repeated(d, p, i + 1, f, zero) == Some((zero, i + 1)));
}

/// `[0-9a-fA-F]`.
pub(super) proof fn lemma_hex_class(p: Quoted, i: nat, met: Met, f: Flags)
    requires
        f.case == Case::Exact,
        !f.spaced,
        !f.swapped,
        i + 11 <= p.len(),
        p[(i + 0) as int] == ('[', false),
        p[(i + 1) as int] == ('0', false),
        p[(i + 2) as int] == ('-', false),
        p[(i + 3) as int] == ('9', false),
        p[(i + 4) as int] == ('a', false),
        p[(i + 5) as int] == ('-', false),
        p[(i + 6) as int] == ('f', false),
        p[(i + 7) as int] == ('A', false),
        p[(i + 8) as int] == ('-', false),
        p[(i + 9) as int] == ('F', false),
        p[(i + 10) as int] == (']', false),
    ensures
        part(Dialect::Kusto, p, i, f, met) == Some((Tree::One(hex_class(), false), i + 11, met)),
{
    let d = Dialect::Kusto;
    let num = range('0', '9');
    let small = range('a', 'f');
    let big = range('A', 'F');
    assert(member(d, p, i + 1, f) == Some((Member::Is('0'), i + 2)));
    assert(member(d, p, i + 3, f) == Some((Member::Is('9'), i + 4)));
    assert(piece(d, p, i + 1, f) == Some((num, i + 4)));
    assert(member(d, p, i + 4, f) == Some((Member::Is('a'), i + 5)));
    assert(member(d, p, i + 6, f) == Some((Member::Is('f'), i + 7)));
    assert(piece(d, p, i + 4, f) == Some((small, i + 7)));
    assert(member(d, p, i + 7, f) == Some((Member::Is('A'), i + 8)));
    assert(member(d, p, i + 9, f) == Some((Member::Is('F'), i + 10)));
    assert(piece(d, p, i + 7, f) == Some((big, i + 10)));
    assert(pieces(d, p, i + 10, f, false) == Some((Seq::<Part>::empty(), false, i + 11)));
    assert(!stray_hyphen(p, i + 7, false));
    assert(pieces(d, p, i + 7, f, false) matches Some((parts, posix, k)) && parts =~= seq![big]
        && !posix && k == i + 11);
    assert(!stray_hyphen(p, i + 4, false));
    assert(pieces(d, p, i + 4, f, false) matches Some((parts, posix, k)) && parts =~= seq![
        small,
        big,
    ] && !posix && k == i + 11);
    assert(!stray_hyphen(p, i + 1, true));
    assert(pieces(d, p, i + 1, f, true) matches Some((parts, posix, k)) && parts =~= hex_class()
        && !posix && k == i + 11);
    assert(class(d, p, i + 1, f) == Some((Tree::One(hex_class(), false), i + 11)));
    part_is(d, p, i, f, met);
}

/// `[0-9]+`, up to the `)`.
proof fn lemma_digit_row_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, digit_text()),
        at(p, i + 6) == Some(')'),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, true) == Some(
            (digit_row(), i + 6, all_lines(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let t = digit_text();
    assert(p[(i + 0) as int] == (t[0], false));
    assert(p[(i + 1) as int] == (t[1], false));
    assert(p[(i + 2) as int] == (t[2], false));
    assert(p[(i + 3) as int] == (t[3], false));
    assert(p[(i + 4) as int] == (t[4], false));
    assert(p[(i + 5) as int] == (t[5], false));
    let digit = Tree::One(digit_class(), false);
    lemma_digit_class_read(p, i, met, all_lines());
    row_is(d, p, i + 6, f, met, false);
    assert(passed(d, p, i + 6, f) == Some(i + 6));
    row_is(d, p, i, f, met, true);
    assert(passed(d, p, i, f) == Some(i));
    then_is(d, p, i + 5, f, met, digit);
    assert(passed(d, p, i + 5, f) == Some(i + 5));
    assert(sign(p, i + 5) == Some((1nat, None::<nat>, false, i + 6)));
    assert(repeated(d, p, i + 5, f, digit) == Some((digits(), i + 6)));
}

/// `(?:0[xX][0-9a-fA-F]*|[0-9]+)`.
proof fn lemma_either_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, seq!['(', '?', ':'] + hex_text() + seq!['|'] + digit_text() + seq![')']),
        at(p, i + 28) == Some(')'),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some((either_number(), i + 28, met)),
        repeated(Dialect::Kusto, p, i + 28, all_lines(), either_number()) == Some(
            (either_number(), i + 28),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let open = seq!['(', '?', ':'];
    let bar = seq!['|'];
    let close = seq![')'];
    lemma_stands(p, i, open + hex_text() + bar + digit_text(), close);
    lemma_stands(p, i, open + hex_text() + bar, digit_text());
    lemma_stands(p, i, open + hex_text(), bar);
    lemma_stands(p, i, open, hex_text());
    assert(p[(i + 0) as int] == (open[0], false));
    assert(p[(i + 1) as int] == (open[1], false));
    assert(p[(i + 2) as int] == (open[2], false));
    assert(p[(i + 20) as int] == (bar[0], false));
    assert(p[(i + 27) as int] == (close[0], false));
    lemma_hex_row_read(p, i + 3, met);
    lemma_digit_row_read(p, i + 21, met);
    alternatives_is(d, p, i + 21, f, met);
    assert(alternatives(d, p, i + 21, f, met) == Some((digit_row(), i + 27, met)));
    alternatives_is(d, p, i + 3, f, met);
    assert(alternatives(d, p, i + 3, f, met) == Some((either_number(), i + 27, met)));
    enclosed_is(d, p, i + 3, f, met);
    part_is(d, p, i, f, met);
    assert(opened(d, p, i) == Some((Opened::Plain, i + 3)));
    assert(passed(d, p, i + 28, f) == Some(i + 28));
    assert(sign(p, i + 28) is None);
}

/// A class of a letter's two forms is read as such.
pub(super) proof fn lemma_pair_read(p: Quoted, i: nat, met: Met, a: char, b: char, f: Flags)
    requires
        f.case == Case::Exact,
        !f.spaced,
        !f.swapped,
        'A' <= a <= 'Z' || 'a' <= a <= 'z',
        'A' <= b <= 'Z' || 'a' <= b <= 'z',
        i + 4 <= p.len(),
        p[(i + 0) as int] == ('[', false),
        p[(i + 1) as int] == (a, false),
        p[(i + 2) as int] == (b, false),
        p[(i + 3) as int] == (']', false),
    ensures
        part(Dialect::Kusto, p, i, f, met) == Some(
            (Tree::One(pair_class(a, b), false), i + 4, met),
        ),
{
    let d = Dialect::Kusto;
    let one_of = range(a, a);
    let two = range(b, b);
    assert(member(d, p, i + 1, f) == Some((Member::Is(a), i + 2)));
    assert(piece(d, p, i + 1, f) == Some((one_of, i + 2)));
    assert(member(d, p, i + 2, f) == Some((Member::Is(b), i + 3)));
    assert(piece(d, p, i + 2, f) == Some((two, i + 3)));
    assert(pieces(d, p, i + 3, f, false) == Some((Seq::<Part>::empty(), false, i + 4)));
    assert(!stray_hyphen(p, i + 2, false));
    assert(pieces(d, p, i + 2, f, false) matches Some((parts, posix, k)) && parts =~= seq![two]
        && !posix && k == i + 4);
    assert(!stray_hyphen(p, i + 1, true));
    assert(pieces(d, p, i + 1, f, true) matches Some((parts, posix, k)) && parts =~= pair_class(
        a,
        b,
    ) && !posix && k == i + 4);
    assert(class(d, p, i + 1, f) == Some((Tree::One(pair_class(a, b), false), i + 4)));
    part_is(d, p, i, f, met);
}

/// Whether each letter of a word has a capital and a small form.
pub open spec fn lettered(w: Seq<(char, char)>) -> bool {
    forall|k: int| 0 <= k < w.len() ==> 'A' <= (#[trigger] w[k]).0 <= 'Z' && 'a' <= w[k].1 <= 'z'
}

/// A word's classes, up to the `|` or the `)`.
pub(super) proof fn lemma_word_read(
    p: Quoted,
    i: nat,
    met: Met,
    w: Seq<(char, char)>,
    first: bool,
    f: Flags,
)
    requires
        f.case == Case::Exact,
        !f.spaced,
        !f.swapped,
        lettered(w),
        stands_in(p, i, word_text(w)),
        word_text(w).len() == 4 * w.len(),
        at(p, i + 4 * w.len()) == Some('|') || at(p, i + 4 * w.len()) == Some(')'),
    ensures
        row(Dialect::Kusto, p, i, f, met, first) == Some((word_row(w), i + 4 * w.len(), f, met)),
    decreases w.len(),
{
    let d = Dialect::Kusto;
    row_is(d, p, i, f, met, first);
    assert(passed(d, p, i, f) == Some(i));
    if w.len() > 0 {
        let (a, b) = w[0];
        let head = seq!['[', a, b, ']'];
        let tail = word_text(w.skip(1));
        assert(word_text(w) =~= head + tail);
        lemma_stands(p, i, head, tail);
        assert(p[(i + 0) as int] == (head[0], false));
        assert(p[(i + 1) as int] == (head[1], false));
        assert(p[(i + 2) as int] == (head[2], false));
        assert(p[(i + 3) as int] == (head[3], false));
        assert('A' <= w[0].0 <= 'Z' && 'a' <= w[0].1 <= 'z');
        let item = Tree::One(pair_class(a, b), false);
        lemma_pair_read(p, i, met, a, b, f);
        assert forall|k: int| 0 <= k < w.skip(1).len() implies 'A' <= (#[trigger] w.skip(1)[k]).0
            <= 'Z' && 'a' <= w.skip(1)[k].1 <= 'z' by {
            assert(w.skip(1)[k] == w[k + 1]);
        }
        lemma_word_read(p, i + 4, met, w.skip(1), false, f);
        if w.len() > 1 {
            assert(tail[0] == '[');
            assert(p[(i + 4 + 0) as int] == (tail[0], false));
        }
        then_is(d, p, i + 4, f, met, item);
        assert(passed(d, p, i + 4, f) == Some(i + 4));
        assert(sign(p, i + 4) is None);
        assert(repeated(d, p, i + 4, f, item) == Some((item, i + 4)));
        part_is(d, p, i, f, met);
    }
}

/// `((?:` and `))` around alternatives are read as the group of what they hold.
pub(super) proof fn lemma_wrapped_read(
    p: Quoted,
    i: nat,
    met: Met,
    inside: Text,
    t: Tree,
    rest: Text,
    first: bool,
)
    requires
        ends_in(p, i, wrapped(inside) + rest),
        starts_well(rest),
        alternatives(Dialect::Kusto, p, i + 4, all_lines(), Met { groups: met.groups + 1, ..met })
            == Some((t, i + 4 + inside.len(), Met { groups: met.groups + 1, ..met })),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + wrapped(inside).len(),
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (
                    before(
                        Tree::Group(Some(met.groups + 1), Box::new(before(t, Tree::Empty))),
                        rest,
                    ),
                    k,
                    f,
                    after,
                ),
            ),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let within = Met { groups: met.groups + 1, ..met };
    let text = wrapped(inside);
    let n = inside.len();
    lemma_behind(p, i, text, rest);
    assert(p[(i + 0) as int] == (text[0], false));
    assert(p[(i + 1) as int] == (text[1], false));
    assert(p[(i + 2) as int] == (text[2], false));
    assert(p[(i + 3) as int] == (text[3], false));
    assert(p[(i + (n + 4)) as int] == (text[n + 4int], false));
    assert(p[(i + (n + 5)) as int] == (text[n + 5int], false));
    let close = (i + 4 + n) as nat;
    // `(?:`.
    enclosed_is(d, p, i + 4, f, within);
    part_is(d, p, i + 1, f, within);
    assert(opened(d, p, i + 1) == Some((Opened::Plain, i + 4)));
    assert(passed(d, p, close + 1, f) == Some(close + 1));
    assert(sign(p, close + 1) is None);
    assert(part(d, p, i + 1, f, within) == Some((t, close + 1, within)));
    row_is(d, p, close + 1, f, within, false);
    lemma_then_last(p, close + 1, within, t);
    row_is(d, p, i + 1, f, within, true);
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    let body = before(t, Tree::Empty);
    assert(row(d, p, i + 1, f, within, true) == Some((body, close + 1, f, within)));
    // The group.
    alternatives_is(d, p, i + 1, f, within);
    enclosed_is(d, p, i + 1, f, within);
    assert(enclosed(d, p, i + 1, f, within) == Some((body, close + 2, within)));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
    let g = Tree::Group(Some(met.groups + 1), Box::new(body));
    assert(part(d, p, i, f, met) == Some((g, close + 2, one_met(met))));
    lemma_then_plain(p, close + 2, f, one_met(met), g, rest);
}

/// `[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)`, up to the `)`.
pub(super) proof fn lemma_whole_row_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, sign_text() + either_text()),
        at(p, i + 33) == Some(')'),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, true) == Some(
            (whole_row(), i + 33, all_lines(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let either = either_text();
    assert(either.len() == 28);
    lemma_stands(p, i, sign_text(), either);
    assert(p[(i + 5 + 0) as int] == (either[0], false));
    assert(p[(i + 5 + 1) as int] == (either[1], false));
    assert(p[(i + 5 + 2) as int] == (either[2], false));
    lemma_either_read(p, i + 5, met);
    lemma_sign_part(p, i, met, all_lines());
    row_is(d, p, i + 33, f, met, false);
    assert(passed(d, p, i + 33, f) == Some(i + 33));
    then_is(d, p, i + 33, f, met, either_number());
    row_is(d, p, i + 5, f, met, false);
    assert(passed(d, p, i + 5, f) == Some(i + 5));
    let after = before(either_number(), Tree::Empty);
    assert(row(d, p, i + 5, f, met, false) == Some((after, i + 33, f, met)));
    then_is(d, p, i + 4, f, met, Tree::One(sign_class(), false));
    row_is(d, p, i, f, met, true);
    assert(p[(i + 0) as int] == (sign_text()[0], false));
    assert(passed(d, p, i, f) == Some(i));
}

/// `\{` and `\}` are read as themselves, a `?` behind them.
proof fn lemma_brace_read(p: Quoted, i: nat, met: Met, c: char)
    requires
        c == '{' || c == '}',
        i + 3 < p.len(),
        p[(i + 0) as int] == ('\\', false),
        p[(i + 1) as int] == (c, false),
        p[(i + 2) as int] == ('?', false),
        at(p, i + 3) == Some('[') || at(p, i + 3) == Some(')'),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some((one(c, Case::Exact), i + 2, met)),
        repeated(Dialect::Kusto, p, i + 2, all_lines(), one(c, Case::Exact)) == Some(
            (maybe_char(c), i + 3),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let t = one(c, Case::Exact);
    reveal(among);
    assert(at(p, i) == Some('\\'));
    assert(at(p, i + 1) == Some(c));
    assert(set_escape(d, p, i + 1, f) == Some(None::<(Part, nat)>));
    assert(place_escape(d, p, i + 1) is None);
    assert(reference(d, p, i + 1, met) == Some(None::<(nat, nat)>));
    assert(character(d, p, i + 1, false) == Some((c, i + 2)));
    assert(escape(d, p, i + 1, f, met) == Some((t, i + 2, met)));
    part_is(d, p, i, f, met);
    assert(passed(d, p, i + 2, f) == Some(i + 2));
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(sign(p, i + 2) == Some((0nat, Some(1nat), false, i + 3)));
}

/// `[-0-9A-Fa-f]`.
proof fn lemma_guid_class(p: Quoted, i: nat)
    requires
        i + 12 <= p.len(),
        p[(i + 0) as int] == ('[', false),
        p[(i + 1) as int] == ('-', false),
        p[(i + 2) as int] == ('0', false),
        p[(i + 3) as int] == ('-', false),
        p[(i + 4) as int] == ('9', false),
        p[(i + 5) as int] == ('A', false),
        p[(i + 6) as int] == ('-', false),
        p[(i + 7) as int] == ('F', false),
        p[(i + 8) as int] == ('a', false),
        p[(i + 9) as int] == ('-', false),
        p[(i + 10) as int] == ('f', false),
        p[(i + 11) as int] == (']', false),
    ensures
        class(Dialect::Kusto, p, i + 1, all_lines()) == Some(
            (Tree::One(guid_class(), false), i + 12),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let hyphen = range('-', '-');
    let num = range('0', '9');
    let big = range('A', 'F');
    let small = range('a', 'f');
    assert(member(d, p, i + 1, f) == Some((Member::Is('-'), i + 2)));
    assert(piece(d, p, i + 1, f) == Some((hyphen, i + 2)));
    assert(member(d, p, i + 2, f) == Some((Member::Is('0'), i + 3)));
    assert(member(d, p, i + 4, f) == Some((Member::Is('9'), i + 5)));
    assert(piece(d, p, i + 2, f) == Some((num, i + 5)));
    assert(member(d, p, i + 5, f) == Some((Member::Is('A'), i + 6)));
    assert(member(d, p, i + 7, f) == Some((Member::Is('F'), i + 8)));
    assert(piece(d, p, i + 5, f) == Some((big, i + 8)));
    assert(member(d, p, i + 8, f) == Some((Member::Is('a'), i + 9)));
    assert(member(d, p, i + 10, f) == Some((Member::Is('f'), i + 11)));
    assert(piece(d, p, i + 8, f) == Some((small, i + 11)));
    assert(pieces(d, p, i + 11, f, false) == Some((Seq::<Part>::empty(), false, i + 12)));
    assert(!stray_hyphen(p, i + 8, false));
    assert(pieces(d, p, i + 8, f, false) matches Some((parts, posix, k)) && parts =~= seq![small]
        && !posix && k == i + 12);
    assert(!stray_hyphen(p, i + 5, false));
    assert(pieces(d, p, i + 5, f, false) matches Some((parts, posix, k)) && parts =~= seq![
        big,
        small,
    ] && !posix && k == i + 12);
    assert(!stray_hyphen(p, i + 2, false));
    assert(pieces(d, p, i + 2, f, false) matches Some((parts, posix, k)) && parts =~= seq![
        num,
        big,
        small,
    ] && !posix && k == i + 12);
    assert(!stray_hyphen(p, i + 1, true));
    assert(pieces(d, p, i + 1, f, true) matches Some((parts, posix, k)) && parts =~= guid_class()
        && !posix && k == i + 12);
    assert(class(d, p, i + 1, f) == Some((Tree::One(guid_class(), false), i + 12)));
}

/// `[-0-9A-Fa-f]{32,}`, a `\` behind it.
proof fn lemma_guid_run_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(
            p,
            i,
            seq!['[', '-', '0', '-', '9', 'A', '-', 'F', 'a', '-', 'f', ']'] + seq![
                '{',
                '3',
                '2',
                ',',
                '}',
            ],
        ),
        at(p, i + 17) == Some('\\'),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some(
            (Tree::One(guid_class(), false), i + 12, met),
        ),
        repeated(Dialect::Kusto, p, i + 12, all_lines(), Tree::One(guid_class(), false)) == Some(
            (guid_run(), i + 17),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let class_text = seq!['[', '-', '0', '-', '9', 'A', '-', 'F', 'a', '-', 'f', ']'];
    let count = seq!['{', '3', '2', ',', '}'];
    lemma_stands(p, i, class_text, count);
    assert(p[(i + 0) as int] == (class_text[0], false));
    assert(p[(i + 1) as int] == (class_text[1], false));
    assert(p[(i + 2) as int] == (class_text[2], false));
    assert(p[(i + 3) as int] == (class_text[3], false));
    assert(p[(i + 4) as int] == (class_text[4], false));
    assert(p[(i + 5) as int] == (class_text[5], false));
    assert(p[(i + 6) as int] == (class_text[6], false));
    assert(p[(i + 7) as int] == (class_text[7], false));
    assert(p[(i + 8) as int] == (class_text[8], false));
    assert(p[(i + 9) as int] == (class_text[9], false));
    assert(p[(i + 10) as int] == (class_text[10], false));
    assert(p[(i + 11) as int] == (class_text[11], false));
    assert(p[(i + 12 + 0) as int] == (count[0], false));
    assert(p[(i + 12 + 1) as int] == (count[1], false));
    assert(p[(i + 12 + 2) as int] == (count[2], false));
    assert(p[(i + 12 + 3) as int] == (count[3], false));
    assert(p[(i + 12 + 4) as int] == (count[4], false));
    lemma_guid_class(p, i);
    part_is(d, p, i, f, met);
    reveal_with_fuel(digits_here, 4);
    assert(digits_here(p, i + 13) == 2);
    assert(passed(d, p, i + 12, f) == Some(i + 12));
    assert(passed(d, p, i + 17, f) == Some(i + 17));
    assert(digits_here(p, i + 15) == 0);
    assert(plain(p, i + 13, i + 15) =~= seq!['3', '2']);
    assert(seq!['3', '2'].drop_last() =~= seq!['3']);
    assert(seq!['3'].drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(crate::text::digits_value, 3);
    assert(crate::text::digits_value(seq!['3']) == 3);
    assert(crate::text::digits_value(seq!['3', '2']) == 32);
    assert(sign(p, i + 12) == Some((32nat, None::<nat>, true, i + 17)));
}

/// `\{?[-0-9A-Fa-f]{32,}\}?`, up to the `)`.
pub(super) proof fn lemma_guid_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, guid_inside()),
        at(p, i + 23) == Some(')'),
    ensures
        alternatives(Dialect::Kusto, p, i, all_lines(), met) == Some((guid_row(), i + 23, met)),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let front = seq!['\\', '{', '?'];
    let class_text = seq!['[', '-', '0', '-', '9', 'A', '-', 'F', 'a', '-', 'f', ']'];
    let count = seq!['{', '3', '2', ',', '}'];
    let back = seq!['\\', '}', '?'];
    assert(guid_inside() =~= front + (class_text + count) + back);
    lemma_stands(p, i, front + (class_text + count), back);
    lemma_stands(p, i, front, class_text + count);
    assert(p[(i + 0) as int] == (front[0], false));
    assert(p[(i + 1) as int] == (front[1], false));
    assert(p[(i + 2) as int] == (front[2], false));
    assert(p[(i + 3 + 0) as int] == ((class_text + count)[0], false));
    assert(p[(i + 20 + 0) as int] == (back[0], false));
    assert(p[(i + 20 + 1) as int] == (back[1], false));
    assert(p[(i + 20 + 2) as int] == (back[2], false));
    assert((class_text + count)[0] == '[');
    lemma_brace_read(p, i, met, '{');
    lemma_guid_run_read(p, i + 3, met);
    lemma_brace_read(p, i + 20, met, '}');
    let open = one('{', Case::Exact);
    let close = one('}', Case::Exact);
    let run = Tree::One(guid_class(), false);
    // From the last item back.
    row_is(d, p, i + 23, f, met, false);
    assert(passed(d, p, i + 23, f) == Some(i + 23));
    then_is(d, p, i + 22, f, met, close);
    row_is(d, p, i + 20, f, met, false);
    assert(passed(d, p, i + 20, f) == Some(i + 20));
    assert(row(d, p, i + 20, f, met, false) == Some((guid_back(), i + 23, f, met)));
    then_is(d, p, i + 15, f, met, run);
    assert(then(d, p, i + 15, f, met, run) == Some(
        (before(guid_run(), guid_back()), i + 23, f, met),
    ));
    row_is(d, p, i + 3, f, met, false);
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(row(d, p, i + 3, f, met, false) == Some(
        (before(guid_run(), guid_back()), i + 23, f, met),
    ));
    then_is(d, p, i + 2, f, met, open);
    row_is(d, p, i, f, met, true);
    assert(passed(d, p, i, f) == Some(i));
    assert(row(d, p, i, f, met, true) == Some((guid_row(), i + 23, f, met)));
    alternatives_is(d, p, i, f, met);
}

/// `[0-9]`.
pub(super) proof fn lemma_digit_class_read(p: Quoted, i: nat, met: Met, f: Flags)
    requires
        f.case == Case::Exact,
        !f.spaced,
        !f.swapped,
        i + 5 <= p.len(),
        p[(i + 0) as int] == ('[', false),
        p[(i + 1) as int] == ('0', false),
        p[(i + 2) as int] == ('-', false),
        p[(i + 3) as int] == ('9', false),
        p[(i + 4) as int] == (']', false),
    ensures
        part(Dialect::Kusto, p, i, f, met) == Some((Tree::One(digit_class(), false), i + 5, met)),
{
    let d = Dialect::Kusto;
    let num = range('0', '9');
    let digit = Tree::One(digit_class(), false);
    assert(member(d, p, i + 1, f) == Some((Member::Is('0'), i + 2)));
    assert(member(d, p, i + 3, f) == Some((Member::Is('9'), i + 4)));
    assert(piece(d, p, i + 1, f) == Some((num, i + 4)));
    assert(pieces(d, p, i + 4, f, false) == Some((Seq::<Part>::empty(), false, i + 5)));
    assert(!stray_hyphen(p, i + 1, true));
    assert(pieces(d, p, i + 1, f, true) matches Some((parts, posix, k)) && parts =~= digit_class()
        && !posix && k == i + 5);
    assert(class(d, p, i + 1, f) == Some((digit, i + 5)));
    part_is(d, p, i, f, met);
}

/// `(?:[0-9]*\.)?`, a `[` behind it.
proof fn lemma_dot_part_read(p: Quoted, i: nat, met: Met)
    requires
        i + 13 < p.len(),
        p[(i + 0) as int] == ('(', false),
        p[(i + 1) as int] == ('?', false),
        p[(i + 2) as int] == (':', false),
        p[(i + 3) as int] == ('[', false),
        p[(i + 4) as int] == ('0', false),
        p[(i + 5) as int] == ('-', false),
        p[(i + 6) as int] == ('9', false),
        p[(i + 7) as int] == (']', false),
        p[(i + 8) as int] == ('*', false),
        p[(i + 9) as int] == ('\\', false),
        p[(i + 10) as int] == ('.', false),
        p[(i + 11) as int] == (')', false),
        p[(i + 12) as int] == ('?', false),
        p[(i + 13) as int] == ('[', false),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some((dot_row(), i + 12, met)),
        repeated(Dialect::Kusto, p, i + 12, all_lines(), dot_row()) == Some(
            (maybe(dot_row()), i + 13),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let digit = Tree::One(digit_class(), false);
    let dot = one('.', Case::Exact);
    reveal(among);
    // `\.`.
    assert(at(p, i + 9) == Some('\\'));
    assert(at(p, i + 10) == Some('.'));
    assert(set_escape(d, p, i + 10, f) == Some(None::<(Part, nat)>));
    assert(place_escape(d, p, i + 10) is None);
    assert(reference(d, p, i + 10, met) == Some(None::<(nat, nat)>));
    assert(character(d, p, i + 10, false) == Some(('.', i + 11)));
    assert(escape(d, p, i + 10, f, met) == Some((dot, i + 11, met)));
    part_is(d, p, i + 9, f, met);
    // From the last item back.
    row_is(d, p, i + 11, f, met, false);
    assert(passed(d, p, i + 11, f) == Some(i + 11));
    then_is(d, p, i + 11, f, met, dot);
    assert(sign(p, i + 11) is None);
    row_is(d, p, i + 9, f, met, false);
    assert(passed(d, p, i + 9, f) == Some(i + 9));
    let last = before(dot, Tree::Empty);
    assert(row(d, p, i + 9, f, met, false) == Some((last, i + 11, f, met)));
    lemma_digit_class_read(p, i + 3, met, all_lines());
    then_is(d, p, i + 8, f, met, digit);
    assert(passed(d, p, i + 8, f) == Some(i + 8));
    assert(passed(d, p, i + 9, f) == Some(i + 9));
    assert(sign(p, i + 8) == Some((0nat, None::<nat>, false, i + 9)));
    row_is(d, p, i + 3, f, met, true);
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(row(d, p, i + 3, f, met, true) == Some((dot_row(), i + 11, f, met)));
    // The group.
    alternatives_is(d, p, i + 3, f, met);
    enclosed_is(d, p, i + 3, f, met);
    part_is(d, p, i, f, met);
    assert(opened(d, p, i) == Some((Opened::Plain, i + 3)));
    assert(passed(d, p, i + 12, f) == Some(i + 12));
    assert(passed(d, p, i + 13, f) == Some(i + 13));
    assert(sign(p, i + 12) == Some((0nat, Some(1nat), false, i + 13)));
}

/// `(?:[eE][-+]?[0-9]*)?`, a `|` behind it.
proof fn lemma_exp_part_read(p: Quoted, i: nat, met: Met)
    requires
        i + 20 < p.len(),
        p[(i + 0) as int] == ('(', false),
        p[(i + 1) as int] == ('?', false),
        p[(i + 2) as int] == (':', false),
        p[(i + 3) as int] == ('[', false),
        p[(i + 4) as int] == ('e', false),
        p[(i + 5) as int] == ('E', false),
        p[(i + 6) as int] == (']', false),
        p[(i + 7) as int] == ('[', false),
        p[(i + 8) as int] == ('-', false),
        p[(i + 9) as int] == ('+', false),
        p[(i + 10) as int] == (']', false),
        p[(i + 11) as int] == ('?', false),
        p[(i + 12) as int] == ('[', false),
        p[(i + 13) as int] == ('0', false),
        p[(i + 14) as int] == ('-', false),
        p[(i + 15) as int] == ('9', false),
        p[(i + 16) as int] == (']', false),
        p[(i + 17) as int] == ('*', false),
        p[(i + 18) as int] == (')', false),
        p[(i + 19) as int] == ('?', false),
        p[(i + 20) as int] == ('|', false),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some((exponent_row(), i + 19, met)),
        repeated(Dialect::Kusto, p, i + 19, all_lines(), exponent_row()) == Some(
            (maybe(exponent_row()), i + 20),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let digit = Tree::One(digit_class(), false);
    let e = Tree::One(e_class(), false);
    // `[0-9]*`.
    lemma_digit_class_read(p, i + 12, met, all_lines());
    row_is(d, p, i + 18, f, met, false);
    assert(passed(d, p, i + 18, f) == Some(i + 18));
    then_is(d, p, i + 17, f, met, digit);
    assert(passed(d, p, i + 17, f) == Some(i + 17));
    assert(passed(d, p, i + 18, f) == Some(i + 18));
    assert(sign(p, i + 17) == Some((0nat, None::<nat>, false, i + 18)));
    row_is(d, p, i + 12, f, met, false);
    assert(passed(d, p, i + 12, f) == Some(i + 12));
    let digits_then = before(any_digits(), Tree::Empty);
    assert(row(d, p, i + 12, f, met, false) == Some((digits_then, i + 18, f, met)));
    // `[-+]?`.
    assert(stands_in(p, i + 7, sign_text()));
    lemma_sign_part(p, i + 7, met, all_lines());
    then_is(d, p, i + 11, f, met, Tree::One(sign_class(), false));
    row_is(d, p, i + 7, f, met, false);
    assert(passed(d, p, i + 7, f) == Some(i + 7));
    let tail = before(maybe_sign(), digits_then);
    assert(row(d, p, i + 7, f, met, false) == Some((tail, i + 18, f, met)));
    // `[eE]`.
    lemma_pair_read(p, i + 3, met, 'e', 'E', all_lines());
    assert(e_class() =~= pair_class('e', 'E'));
    then_is(d, p, i + 7, f, met, e);
    assert(passed(d, p, i + 7, f) == Some(i + 7));
    assert(sign(p, i + 7) is None);
    row_is(d, p, i + 3, f, met, true);
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(row(d, p, i + 3, f, met, true) == Some((exponent_row(), i + 18, f, met)));
    // The group.
    alternatives_is(d, p, i + 3, f, met);
    enclosed_is(d, p, i + 3, f, met);
    part_is(d, p, i, f, met);
    assert(opened(d, p, i) == Some((Opened::Plain, i + 3)));
    assert(passed(d, p, i + 19, f) == Some(i + 19));
    assert(passed(d, p, i + 20, f) == Some(i + 20));
    assert(sign(p, i + 19) == Some((0nat, Some(1nat), false, i + 20)));
}

/// `(?:[0-9]*\.)?[0-9]+(?:[eE][-+]?[0-9]*)?`, up to the `|`.
proof fn lemma_mantissa_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, mantissa_text()),
        i + 39 < p.len(),
        p[(i + 39) as int] == ('|', false),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, true) == Some(
            (mantissa_row(), i + 39, all_lines(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let t = mantissa_text();
    assert(t.len() == 39);
    assert(p[(i + 0) as int] == (t[0], false));
    assert(p[(i + 1) as int] == (t[1], false));
    assert(p[(i + 2) as int] == (t[2], false));
    assert(p[(i + 3) as int] == (t[3], false));
    assert(p[(i + 4) as int] == (t[4], false));
    assert(p[(i + 5) as int] == (t[5], false));
    assert(p[(i + 6) as int] == (t[6], false));
    assert(p[(i + 7) as int] == (t[7], false));
    assert(p[(i + 8) as int] == (t[8], false));
    assert(p[(i + 9) as int] == (t[9], false));
    assert(p[(i + 10) as int] == (t[10], false));
    assert(p[(i + 11) as int] == (t[11], false));
    assert(p[(i + 12) as int] == (t[12], false));
    assert(p[(i + 13) as int] == (t[13], false));
    assert(p[(i + 14) as int] == (t[14], false));
    assert(p[(i + 15) as int] == (t[15], false));
    assert(p[(i + 16) as int] == (t[16], false));
    assert(p[(i + 17) as int] == (t[17], false));
    assert(p[(i + 18) as int] == (t[18], false));
    assert(p[(i + 19) as int] == (t[19], false));
    assert(p[(i + 20) as int] == (t[20], false));
    assert(p[(i + 21) as int] == (t[21], false));
    assert(p[(i + 22) as int] == (t[22], false));
    assert(p[(i + 23) as int] == (t[23], false));
    assert(p[(i + 24) as int] == (t[24], false));
    assert(p[(i + 25) as int] == (t[25], false));
    assert(p[(i + 26) as int] == (t[26], false));
    assert(p[(i + 27) as int] == (t[27], false));
    assert(p[(i + 28) as int] == (t[28], false));
    assert(p[(i + 29) as int] == (t[29], false));
    assert(p[(i + 30) as int] == (t[30], false));
    assert(p[(i + 31) as int] == (t[31], false));
    assert(p[(i + 32) as int] == (t[32], false));
    assert(p[(i + 33) as int] == (t[33], false));
    assert(p[(i + 34) as int] == (t[34], false));
    assert(p[(i + 35) as int] == (t[35], false));
    assert(p[(i + 36) as int] == (t[36], false));
    assert(p[(i + 37) as int] == (t[37], false));
    assert(p[(i + 38) as int] == (t[38], false));
    let digit = Tree::One(digit_class(), false);
    lemma_dot_part_read(p, i, met);
    lemma_digit_class_read(p, i + 13, met, all_lines());
    lemma_exp_part_read(p, i + 19, met);
    row_is(d, p, i + 39, f, met, false);
    assert(passed(d, p, i + 39, f) == Some(i + 39));
    then_is(d, p, i + 38, f, met, exponent_row());
    row_is(d, p, i + 19, f, met, false);
    assert(passed(d, p, i + 19, f) == Some(i + 19));
    let last = before(maybe(exponent_row()), Tree::Empty);
    assert(row(d, p, i + 19, f, met, false) == Some((last, i + 39, f, met)));
    then_is(d, p, i + 18, f, met, digit);
    assert(passed(d, p, i + 18, f) == Some(i + 18));
    assert(passed(d, p, i + 19, f) == Some(i + 19));
    assert(sign(p, i + 18) == Some((1nat, None::<nat>, false, i + 19)));
    row_is(d, p, i + 13, f, met, false);
    assert(passed(d, p, i + 13, f) == Some(i + 13));
    assert(row(d, p, i + 13, f, met, false) == Some((number_tail(), i + 39, f, met)));
    then_is(d, p, i + 12, f, met, dot_row());
    row_is(d, p, i, f, met, true);
    assert(passed(d, p, i, f) == Some(i));
}

/// What stands inside a real's `((?:` and `))`.
pub(super) proof fn lemma_real_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, real_inside()),
        at(p, i + 92) == Some(')'),
    ensures
        alternatives(Dialect::Kusto, p, i, all_lines(), met) == Some((real_row(), i + 92, met)),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let open = seq!['(', '?', ':'];
    let bar = seq!['|'];
    let close = seq![')'];
    let hex = hex_text();
    let mant = mantissa_text();
    let inf = word_text(inf_word());
    let nan = word_text(nan_word());
    reveal_with_fuel(word_text, 4);
    assert(inf.len() == 12);
    assert(nan.len() == 12);
    assert(mant.len() == 39);
    let a = sign_text() + open;
    let b = a + hex;
    let c = b + bar;
    let dd = c + mant;
    let e = dd + bar;
    let g = e + inf;
    let h = g + bar;
    let j = h + nan;
    assert(real_inside() =~= j + close);
    lemma_stands(p, i, j, close);
    lemma_stands(p, i, h, nan);
    lemma_stands(p, i, g, bar);
    lemma_stands(p, i, e, inf);
    lemma_stands(p, i, dd, bar);
    lemma_stands(p, i, c, mant);
    lemma_stands(p, i, b, bar);
    lemma_stands(p, i, a, hex);
    lemma_stands(p, i, sign_text(), open);
    assert(p[(i + 5 + 0) as int] == (open[0], false));
    assert(p[(i + 5 + 1) as int] == (open[1], false));
    assert(p[(i + 5 + 2) as int] == (open[2], false));
    assert(p[(i + 25 + 0) as int] == (bar[0], false));
    assert(p[(i + 65 + 0) as int] == (bar[0], false));
    assert(p[(i + 78 + 0) as int] == (bar[0], false));
    assert(p[(i + 91 + 0) as int] == (close[0], false));
    assert(lettered(inf_word()));
    assert(lettered(nan_word()));
    // The alternatives, from the last one back.
    lemma_hex_row_read(p, i + 8, met);
    lemma_mantissa_read(p, i + 26, met);
    lemma_word_read(p, i + 66, met, inf_word(), true, all_lines());
    lemma_word_read(p, i + 79, met, nan_word(), true, all_lines());
    alternatives_is(d, p, i + 79, f, met);
    assert(alternatives(d, p, i + 79, f, met) == Some((word_row(nan_word()), i + 91, met)));
    alternatives_is(d, p, i + 66, f, met);
    assert(alternatives(d, p, i + 66, f, met) == Some((name_row(), i + 91, met)));
    alternatives_is(d, p, i + 26, f, met);
    let both = Tree::Either(Box::new(mantissa_row()), Box::new(name_row()));
    assert(alternatives(d, p, i + 26, f, met) == Some((both, i + 91, met)));
    alternatives_is(d, p, i + 8, f, met);
    assert(alternatives(d, p, i + 8, f, met) == Some((real_either(), i + 91, met)));
    // `(?:`, and the sign in front of it.
    enclosed_is(d, p, i + 8, f, met);
    part_is(d, p, i + 5, f, met);
    assert(opened(d, p, i + 5) == Some((Opened::Plain, i + 8)));
    assert(passed(d, p, i + 92, f) == Some(i + 92));
    assert(sign(p, i + 92) is None);
    row_is(d, p, i + 92, f, met, false);
    then_is(d, p, i + 92, f, met, real_either());
    lemma_sign_part(p, i, met, all_lines());
    row_is(d, p, i + 5, f, met, false);
    assert(passed(d, p, i + 5, f) == Some(i + 5));
    let after = before(real_either(), Tree::Empty);
    assert(row(d, p, i + 5, f, met, false) == Some((after, i + 92, f, met)));
    then_is(d, p, i + 4, f, met, Tree::One(sign_class(), false));
    row_is(d, p, i, f, met, true);
    assert(p[(i + 0) as int] == (sign_text()[0], false));
    assert(passed(d, p, i, f) == Some(i));
    assert(row(d, p, i, f, met, true) == Some((real_row(), i + 92, f, met)));
    alternatives_is(d, p, i, f, met);
}

/// `true`, `false` or a whole number, up to the `)`.
pub(super) proof fn lemma_bool_read(p: Quoted, i: nat, met: Met)
    requires
        stands_in(p, i, bool_inside()),
        at(p, i + bool_inside().len()) == Some(')'),
    ensures
        bool_inside().len() == 71,
        alternatives(Dialect::Kusto, p, i, all_lines(), met) == Some((bool_row(), i + 71, met)),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let yes = word_text(true_word());
    let no = word_text(false_word());
    let bar = seq!['|'];
    let number = sign_text() + either_text();
    reveal_with_fuel(word_text, 6);
    assert(yes.len() == 16);
    assert(no.len() == 20);
    assert(either_text().len() == 28);
    assert(bool_inside() =~= yes + bar + no + bar + number);
    assert(bool_inside().len() == 71);
    lemma_stands(p, i, yes + bar + no + bar, number);
    lemma_stands(p, i, yes + bar + no, bar);
    lemma_stands(p, i, yes + bar, no);
    lemma_stands(p, i, yes, bar);
    assert(p[(i + 16 + 0) as int] == (bar[0], false));
    assert(p[(i + 37 + 0) as int] == (bar[0], false));
    assert(lettered(true_word()));
    assert(lettered(false_word()));
    lemma_word_read(p, i, met, true_word(), true, all_lines());
    lemma_word_read(p, i + 17, met, false_word(), true, all_lines());
    lemma_whole_row_read(p, i + 38, met);
    alternatives_is(d, p, i + 38, f, met);
    assert(alternatives(d, p, i + 38, f, met) == Some((whole_row(), i + 71, met)));
    alternatives_is(d, p, i + 17, f, met);
    alternatives_is(d, p, i, f, met);
}

} // verus!
