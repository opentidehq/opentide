//! Each piece of a glob as a regular expression, which is written as
//! [`globbed`] writes the piece and takes what the piece takes.
use opentide_semantics::regular::{
    Bit, Span, bit_text, cut, is_bit, is_row, row_text, rows_text, spans_text, take,
    takes as bit_takes,
};
use opentide_semantics::value::Text;
use opentide_semantics::words::Case;
use opentide_spec::char_utf8_len;
use vstd::prelude::*;

use crate::falco::fnmatch::Member;
use crate::falco::globbed;
use crate::falco::meaning::case_of;

use super::bits::*;
use super::gathered::{Piece, all_erased, erased, erased_run, is_written};
use super::rows::{are_good, held, is_good, row, takes, wide};

verus! {

// The ranges.
pub open spec fn any_bit(path: bool) -> Bit {
    if path {
        Bit::Class(true, seq![just(plain('/'))])
    } else {
        Bit::Any
    }
}

pub open spec fn of_size_spans(size: nat, path: bool) -> Seq<Span> {
    if size == 1 {
        if path {
            seq![span(code('\0'), plain('.')), span(plain('0'), code('\u{7f}'))]
        } else {
            seq![span(code('\0'), code('\u{7f}'))]
        }
    } else if size == 2 {
        seq![span(plain('\u{80}'), plain('\u{7ff}'))]
    } else if size == 3 {
        seq![span(plain('\u{800}'), plain('\u{ffff}'))]
    } else {
        seq![span(plain('\u{10000}'), plain('\u{10ffff}'))]
    }
}

pub open spec fn of_size_bit(size: nat, path: bool) -> Bit {
    Bit::Class(false, of_size_spans(size, path))
}

/// [`globbed::bytes`] as parts.
pub open spec fn bytes_bits(count: nat, more: bool, path: bool) -> Seq<Bit>
    decreases count, 1nat, 0nat,
{
    if count == 0 {
        if more {
            seq![Bit::Many(Box::new(any_bit(path)), false)]
        } else {
            Seq::empty()
        }
    } else if count == 1 {
        if !more {
            seq![of_size_bit(1, path)]
        } else {
            seq![Bit::Many(Box::new(any_bit(path)), true)]
        }
    } else {
        seq![Bit::Either(rows_from(1, count, more, path))]
    }
}

pub open spec fn rows_from(size: nat, count: nat, more: bool, path: bool) -> Seq<Seq<Bit>>
    decreases count, 0nat, 5 - size,
{
    if size < 1 || size > 4 || count < 2 || (size > count && !more) {
        Seq::empty()
    } else {
        let left: nat = if size <= count {
            (count - size) as nat
        } else {
            0
        };
        seq![seq![of_size_bit(size, path)] + bytes_bits(left, more, path)] + rows_from(
            size + 1,
            count,
            more,
            path,
        )
    }
}

proof fn lemma_of_size_text(size: nat, path: bool)
    requires
        1 <= size <= 4,
    ensures
        bit_text(of_size_bit(size, path)) == globbed::of_size(size, path),
        is_bit(of_size_bit(size, path)),
{
    reveal_strlit("[\\x00-.0-\\x7f]");
    reveal_strlit("[\\x00-\\x7f]");
    reveal_strlit("[\u{80}-\u{7ff}]");
    reveal_strlit("[\u{800}-\u{ffff}]");
    reveal_strlit("[\u{10000}-\u{10ffff}]");
    reveal_with_fuel(spans_text, 3);
    assert(bit_text(of_size_bit(size, path)) =~= globbed::of_size(size, path));
}

pub proof fn lemma_any_text(path: bool, some: bool)
    ensures
        bit_text(Bit::Many(Box::new(any_bit(path)), some)) == if !some {
            globbed::any(path)
        } else if path {
            "[^/]+"@
        } else {
            ".+"@
        },
        is_bit(Bit::Many(Box::new(any_bit(path)), some)),
{
    reveal_strlit("[^/]*");
    reveal_strlit(".*");
    reveal_strlit("[^/]+");
    reveal_strlit(".+");
    reveal_with_fuel(spans_text, 2);
    reveal_with_fuel(bit_text, 2);
    reveal_with_fuel(is_bit, 2);
    let spans = seq![just(plain('/'))];
    assert(spans_text(spans.skip(1)) =~= Seq::<char>::empty());
    assert(spans_text(spans) =~= seq!['/']);
    assert(bit_text(Bit::Many(Box::new(any_bit(path)), some)) =~= if !some {
        globbed::any(path)
    } else if path {
        "[^/]+"@
    } else {
        ".+"@
    });
}

/// Rows with `|` between them, one more before.
proof fn lemma_rows_first(first: Seq<Bit>, more: Seq<Seq<Bit>>)
    ensures
        rows_text(seq![first] + more) == row_text(first) + (if more.len() > 0 {
            seq!['|'] + rows_text(more)
        } else {
            Seq::empty()
        }),
{
    let all = seq![first] + more;
    assert(all[0] == first);
    assert(all.skip(1) =~= more);
    if more.len() == 0 {
        assert(rows_text(all) =~= row_text(first));
        assert(row_text(first) + Seq::<char>::empty() =~= row_text(first));
    } else {
        assert(rows_text(all) =~= row_text(first) + (seq!['|'] + rows_text(more)));
    }
}

pub proof fn lemma_bytes_text(count: nat, more: bool, path: bool)
    ensures
        row_text(bytes_bits(count, more, path)) == globbed::bytes(count, more, path),
        is_row(bytes_bits(count, more, path)),
        count > 0 || more ==> bytes_bits(count, more, path).len() > 0,
    decreases count, 1nat, 0nat,
{
    if count == 0 {
        if more {
            lemma_any_text(path, false);
            lemma_row_one(Bit::Many(Box::new(any_bit(path)), false));
        } else {
            assert(row_text(bytes_bits(count, more, path)) =~= Seq::<char>::empty());
        }
    } else if count == 1 {
        if !more {
            lemma_of_size_text(1, path);
            lemma_row_one(of_size_bit(1, path));
        } else {
            lemma_any_text(path, true);
            lemma_row_one(Bit::Many(Box::new(any_bit(path)), true));
        }
    } else {
        let rows = rows_from(1, count, more, path);
        lemma_choices_text(1, count, more, path);
        let one = Bit::Either(rows);
        lemma_row_one(one);
        reveal_strlit("(?:");
        reveal_strlit(")");
        assert(Seq::<char>::empty() + rows_text(rows) =~= rows_text(rows));
        assert(bit_text(one) =~= "(?:"@ + rows_text(rows) + ")"@);
        assert(is_bit(one));
    }
}

proof fn lemma_choices_text(size: nat, count: nat, more: bool, path: bool)
    requires
        1 <= size <= 5,
        count >= 2,
    ensures
        globbed::choices(size, count, more, path) == (if size > 1 && rows_from(
            size,
            count,
            more,
            path,
        ).len() > 0 {
            seq!['|']
        } else {
            Seq::empty()
        }) + rows_text(rows_from(size, count, more, path)),
        forall|i: int|
            0 <= i < rows_from(size, count, more, path).len() ==> (#[trigger] rows_from(
                size,
                count,
                more,
                path,
            )[i]).len() > 0 && is_row(rows_from(size, count, more, path)[i]),
        size == 1 ==> rows_from(size, count, more, path).len() > 0,
    decreases count, 0nat, 5 - size,
{
    let all = rows_from(size, count, more, path);
    if size > 4 || (size > count && !more) {
        assert(Seq::<char>::empty() + rows_text(all) =~= Seq::<char>::empty());
    } else {
        let left: nat = if size <= count {
            (count - size) as nat
        } else {
            0
        };
        let first = seq![of_size_bit(size, path)] + bytes_bits(left, more, path);
        let rest = rows_from(size + 1, count, more, path);
        assert(all =~= seq![first] + rest);
        lemma_of_size_text(size, path);
        lemma_row_one(of_size_bit(size, path));
        lemma_bytes_text(left, more, path);
        lemma_row_text_join(seq![of_size_bit(size, path)], bytes_bits(left, more, path));
        lemma_choices_text(size + 1, count, more, path);
        lemma_rows_first(first, rest);
        reveal_strlit("|");
        let bar = if size > 1 {
            seq!['|']
        } else {
            Seq::<char>::empty()
        };
        assert(globbed::choices(size, count, more, path) =~= bar + rows_text(all));
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).len() > 0 && is_row(
            all[i],
        ) by {
            if i > 0 {
                assert(all[i] == rest[i - 1]);
            }
        }
    }
}

// What they take.
/// Whether the characters between two places are as many bytes as asked, and in
/// a `path` have no `/`.
pub open spec fn taken_bytes(
    count: nat,
    more: bool,
    path: bool,
    s: Text,
    from: int,
    to: int,
) -> bool {
    &&& 0 <= from <= to <= s.len()
    &&& path ==> no_slash(s, from, to)
    &&& wide(s, from, to) >= count
    &&& !more ==> wide(s, from, to) == count
}

proof fn lemma_of_size_take(size: nat, path: bool, case: Case, c: char)
    requires
        1 <= size <= 4,
        case is Exact || case is Ascii,
    ensures
        opentide_semantics::regular::has(of_size_bit(size, path), case, c) == (char_utf8_len(c)
            == size && (path ==> c != '/')),
{
    let spans = of_size_spans(size, path);
    assert(opentide_semantics::regular::has(of_size_bit(size, path), case, c) == hit(
        spans,
        case,
        c,
    ));
    assert forall|a: Span| #![trigger seq![a]] hit(seq![a], case, c) == within(a, case, c) by {
        lemma_hit_one(a, case, c);
    }
    if spans.len() == 1 {
        assert(spans =~= seq![spans[0]]);
    } else {
        assert(spans =~= seq![spans[0]] + seq![spans[1]]);
        lemma_hit_join(seq![spans[0]], seq![spans[1]], case, c);
    }
}

pub proof fn lemma_any_take(path: bool, some: bool, case: Case, s: Text, from: int, to: int)
    requires
        case is Exact || case is Ascii,
    ensures
        bit_takes(Bit::Many(Box::new(any_bit(path)), some), case, s, from, to) == (0 <= from <= to
            <= s.len() && (some ==> from < to) && (path ==> no_slash(s, from, to))),
{
    reveal_with_fuel(bit_takes, 2);
    let spans = seq![just(plain('/'))];
    assert forall|c: char| #[trigger]
        opentide_semantics::regular::has(any_bit(path), case, c) == (path ==> c != '/') by {
        if path {
            lemma_hit_one(spans[0], case, c);
            assert(spans =~= seq![spans[0]]);
            assert(opentide_semantics::regular::has(any_bit(path), case, c) == !hit(
                spans,
                case,
                c,
            ));
        }
    }
    let one = any_bit(path);
    let every = forall|k: int|
        from <= k < to ==> opentide_semantics::regular::has(one, case, #[trigger] s[k]);
    if path {
        if every {
            assert forall|k: int| from <= k < to implies #[trigger] s[k] != '/' by {
                assert(opentide_semantics::regular::has(one, case, s[k]));
            }
        }
        if no_slash(s, from, to) {
            assert forall|k: int| from <= k < to implies opentide_semantics::regular::has(
                one,
                case,
                #[trigger] s[k],
            ) by {}
        }
    }
}

proof fn lemma_wide_least(s: Text, from: int, to: int)
    requires
        0 <= from <= to <= s.len(),
    ensures
        wide(s, from, to) >= to - from,
    decreases to - from,
{
    if from < to {
        lemma_wide_least(s, from + 1, to);
    }
}

pub proof fn lemma_bytes_take(
    count: nat,
    more: bool,
    path: bool,
    case: Case,
    s: Text,
    from: int,
    to: int,
)
    requires
        case is Exact || case is Ascii,
        0 <= from <= s.len(),
    ensures
        take(bytes_bits(count, more, path), case, s, from, to) == taken_bytes(
            count,
            more,
            path,
            s,
            from,
            to,
        ),
    decreases count, 1nat, 0nat,
{
    reveal_with_fuel(take, 2);
    if 0 <= from <= to <= s.len() {
        lemma_wide_least(s, from, to);
    }
    if take(bytes_bits(count, more, path), case, s, from, to) {
        lemma_take_inside(bytes_bits(count, more, path), case, s, from, to);
    }
    if count == 0 {
        if more {
            lemma_take_one(Bit::Many(Box::new(any_bit(path)), false), case, s, from, to);
            lemma_any_take(path, false, case, s, from, to);
        } else {
            assert(bytes_bits(count, more, path) =~= Seq::<Bit>::empty());
        }
    } else if count == 1 {
        if !more {
            let one = of_size_bit(1, path);
            lemma_take_one(one, case, s, from, to);
            reveal_with_fuel(bit_takes, 2);
            if from < s.len() {
                lemma_of_size_take(1, path, case, s[from]);
                assert(wide(s, from + 1, from + 1) == 0);
                if from + 1 < to && to <= s.len() {
                    lemma_wide_least(s, from + 1, to);
                }
            }
        } else {
            lemma_take_one(Bit::Many(Box::new(any_bit(path)), true), case, s, from, to);
            lemma_any_take(path, true, case, s, from, to);
        }
    } else {
        let rows = rows_from(1, count, more, path);
        let one = Bit::Either(rows);
        lemma_take_one(one, case, s, from, to);
        lemma_either(1, count, more, path, case, s, from, to);
        reveal_with_fuel(bit_takes, 2);
        assert(bit_takes(one, case, s, from, to) == (0 <= from <= to <= s.len() && some_row(
            rows,
            case,
            s,
            from,
            to,
        )));
    }
}

pub open spec fn some_row(rows: Seq<Seq<Bit>>, case: Case, s: Text, from: int, to: int) -> bool {
    exists|i: int| 0 <= i < rows.len() && take(#[trigger] rows[i], case, s, from, to)
}

/// The rows from a size on take what starts with a character of that size or a
/// longer one, and has the bytes asked.
proof fn lemma_either(
    size: nat,
    count: nat,
    more: bool,
    path: bool,
    case: Case,
    s: Text,
    from: int,
    to: int,
)
    requires
        case is Exact || case is Ascii,
        0 <= from <= s.len(),
        1 <= size <= 5,
        count >= 2,
    ensures
        some_row(rows_from(size, count, more, path), case, s, from, to) == (from < s.len() && from
            < to && char_utf8_len(s[from]) >= size && taken_bytes(count, more, path, s, from, to)),
    decreases count, 0nat, 5 - size,
{
    let all = rows_from(size, count, more, path);
    let want = from < s.len() && from < to && char_utf8_len(s[from]) >= size && taken_bytes(
        count,
        more,
        path,
        s,
        from,
        to,
    );
    if size > 4 || (size > count && !more) {
        assert(all.len() == 0);
    } else {
        let left: nat = if size <= count {
            (count - size) as nat
        } else {
            0
        };
        let head = of_size_bit(size, path);
        let behind = bytes_bits(left, more, path);
        let first = seq![head] + behind;
        let rest = rows_from(size + 1, count, more, path);
        assert(all =~= seq![first] + rest);
        lemma_either(size + 1, count, more, path, case, s, from, to);
        // What the first row takes.
        let is_first = from < s.len() && from < to && char_utf8_len(s[from]) == size && taken_bytes(
            count,
            more,
            path,
            s,
            from,
            to,
        );
        assert(take(first, case, s, from, to) == is_first) by {
            lemma_take_join(seq![head], behind, case, s, from, to);
            if from < s.len() {
                lemma_of_size_take(size, path, case, s[from]);
                lemma_bytes_take(left, more, path, case, s, from + 1, to);
                lemma_take_one(head, case, s, from, from + 1);
                reveal_with_fuel(bit_takes, 2);
            }
            if take(first, case, s, from, to) {
                let mid = choose|mid: int| #[trigger]
                    take(seq![head], case, s, from, mid) && take(behind, case, s, mid, to);
                lemma_take_one(head, case, s, from, mid);
                reveal_with_fuel(bit_takes, 2);
                assert(mid == from + 1);
                assert(wide(s, from, to) == size + wide(s, from + 1, to));
                assert(no_slash(s, from + 1, to) && path ==> no_slash(s, from, to));
            }
            if is_first {
                assert(wide(s, from, to) == size + wide(s, from + 1, to));
                assert(path ==> no_slash(s, from + 1, to));
                assert(take(seq![head], case, s, from, from + 1));
                assert(take(behind, case, s, from + 1, to));
            }
        }
        if some_row(all, case, s, from, to) {
            let i = choose|i: int| 0 <= i < all.len() && take(#[trigger] all[i], case, s, from, to);
            if i == 0 {
                assert(all[0] == first);
            } else {
                assert(all[i] == rest[i - 1]);
                assert(take(rest[i - 1], case, s, from, to));
                assert(some_row(rest, case, s, from, to));
            }
        }
        if want {
            if char_utf8_len(s[from]) == size {
                assert(wide(s, from, to) >= size);
                assert(all[0] == first);
                assert(take(all[0], case, s, from, to));
            } else {
                assert(some_row(rest, case, s, from, to));
                let i = choose|i: int|
                    0 <= i < rest.len() && take(#[trigger] rest[i], case, s, from, to);
                assert(all[i + 1] == rest[i]);
                assert(take(all[i + 1], case, s, from, to));
            }
        }
    }
}

} // verus!
