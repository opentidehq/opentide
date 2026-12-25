//! Whether two field names are within a few edits of each other: the optimal string alignment
//! distance is at most a limit, answered without measuring more of it than the limit needs.
//!
//! Verus: proved in #4747

use std::cmp::min;

use opentide_core::suggest::osa_distance;
#[cfg(verus_keep_ghost)]
use opentide_core::suggest::{least, lemma_osa_ends, lemma_osa_gap, lemma_osa_max, osa};
use vstd::prelude::*;

/// The longest remainder [`bounded_osa`] measures on the stack.
#[verus_verify]
const BOUNDED_MAX: usize = 48;

/// The cells of a row of its table: one for each length up to the longest.
#[verus_verify]
const CELLS: usize = BOUNDED_MAX + 1;

/// Whether `one` and `other` are within `limit` edits of each other, the optimal string alignment
/// distance over characters (`strsim::osa_distance(one, other) <= limit`).
///
/// For ASCII text the text the two share at both ends is set aside first (it changes no distance).
/// With one edit allowed what remains decides it by its shape, with no distance computed: one edit
/// changes at most two characters of each side, and all of them lie between the shared ends. With
/// two edits or more the edits may lie far apart, so the remainders are measured.
#[verus_spec(r =>
    ensures
        r == (osa(one@, other@) <= limit),
)]
pub(crate) fn within(one: &str, other: &str, limit: usize) -> bool {
    if !(one.is_ascii() && other.is_ascii()) {
        return osa_distance(one, other) <= limit;
    }
    let (left, right) = (one.as_bytes(), other.as_bytes());
    proof! {
        vstd::string::is_ascii_spec_bytes(one);
        vstd::string::is_ascii_spec_bytes(other);
        assert(text(left@) =~= one@);
        assert(text(right@) =~= other@);
    }
    let mut head = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            head <= left@.len(),
            head <= right@.len(),
            forall|k: int| 0 <= k < head ==> left@[k] == right@[k],
        decreases left@.len() - head,
    ))]
    while head < left.len() && head < right.len() && left[head] == right[head] {
        head += 1;
    }
    let mut tail = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            head <= left@.len(),
            head <= right@.len(),
            tail <= left@.len() - head,
            tail <= right@.len() - head,
            forall|i: int|
                left@.len() - tail <= i < left@.len() ==> #[trigger] left@[i] == right@[i + right@.len()
                    - left@.len()],
        decreases left@.len() - tail,
    ))]
    while tail < left.len() - head
        && tail < right.len() - head
        && left[left.len() - 1 - tail] == right[right.len() - 1 - tail]
    {
        tail += 1;
    }
    proof_decl! { let ghost (all_left, all_right) = (left@, right@); }
    let left = &left[head..left.len() - tail];
    let right = &right[head..right.len() - tail];
    proof! {
        lemma_shared_ends(all_left, all_right, head as int, tail as int);
        assert(text(left@) =~= one@.subrange(head as int, one@.len() - tail));
        assert(text(right@) =~= other@.subrange(head as int, other@.len() - tail));
    }
    if limit == 1 {
        // Neither remainder starts, or ends, with the other's character: an insertion, a deletion
        // or a substitution is one character against none or one, and a swapped pair is two
        // against two that read each other's way round.
        proof! { lemma_one_edit(text(left@), text(right@)); }
        if left.len() <= 1 && right.len() <= 1 {
            return true;
        }
        return left.len() == 2 && right.len() == 2 && left[0] == right[1] && left[1] == right[0];
    }
    if left.len() >= CELLS || right.len() >= CELLS {
        return osa_distance(one, other) <= limit;
    }
    bounded_osa(left, right, limit)
}

/// `osa(left, right) <= limit` for ASCII text of at most [`BOUNDED_MAX`] bytes each, without an
/// allocation: only the cells of the table within `limit` of its diagonal can be within the limit,
/// values past it are all "over", and the walk stops at the first row that is all over: no later
/// row has a smaller value (a swapped pair reaches back two rows, to a cell that is one edit at
/// most below one of the row between).
#[verus_spec(r =>
    requires
        left@.len() <= BOUNDED_MAX,
        right@.len() <= BOUNDED_MAX,
    ensures
        r == (osa(text(left@), text(right@)) <= limit),
)]
#[expect(
    clippy::too_many_lines,
    reason = "most of them are the proof, which a normal build erases"
)]
fn bounded_osa(left: &[u8], right: &[u8], limit: usize) -> bool {
    proof_decl! { let ghost (a, b) = (text(left@), text(right@)); }
    proof! { lemma_osa_max(a, b); }
    // No two texts this short are further apart, so a larger limit decides the same.
    let bound = min(limit, BOUNDED_MAX);
    let (rows, cols) = (left.len(), right.len());
    proof! { lemma_osa_gap(a, b); }
    if rows > cols + bound || cols > rows + bound {
        return false;
    }
    // Values are kept at `over`, one past the bound: all that matters is whether one is within it.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "`bound` is at most `BOUNDED_MAX`"
    )]
    let over = (bound + 1) as u8;
    let mut two_back = [over; CELLS];
    let mut one_back = [over; CELLS];
    let mut col = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            col <= cols + 1,
            cols == b.len() <= BOUNDED_MAX,
            over == bound + 1 <= BOUNDED_MAX + 1,
            forall|j: int| 0 <= j < col ==> #[trigger] one_back@[j] == capped(a, b, 0, j, over as int),
        decreases cols + 1 - col,
    ))]
    while col <= cols {
        proof! { lemma_edges(a, b, 0, col as int); }
        one_back[col] = cap(col, over);
        col += 1;
    }
    let mut row = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= row <= rows + 1,
            a == text(left@),
            b == text(right@),
            rows == a.len() <= BOUNDED_MAX,
            cols == b.len() <= BOUNDED_MAX,
            bound <= BOUNDED_MAX,
            (osa(a, b) <= bound) == (osa(a, b) <= limit),
            rows <= cols + bound,
            cols <= rows + bound,
            over == bound + 1,
            row_is(one_back@, a, b, row - 1, over as int),
            row >= 2 ==> row_is(two_back@, a, b, row - 2, over as int),
        decreases rows + 1 - row,
    ))]
    while row <= rows {
        let mut current = [over; CELLS];
        current[0] = cap(row, over);
        let mut smallest = current[0];
        let first = if row > bound { row - bound } else { 1 };
        let last = min(row + bound, cols);
        proof! {
            lemma_edges(a, b, row as int, 0);
            assert forall|j: int| 1 <= j < first && j <= cols implies over == #[trigger] capped(
                a,
                b,
                row as int,
                j,
                over as int,
            ) by {
                lemma_edges(a, b, row as int, j);
            }
        }
        let mut col = first;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= row <= rows,
                a == text(left@),
                b == text(right@),
                rows == a.len() <= BOUNDED_MAX,
                cols == b.len() <= BOUNDED_MAX,
                bound <= BOUNDED_MAX,
                over == bound + 1,
                row_is(one_back@, a, b, row - 1, over as int),
                row >= 2 ==> row_is(two_back@, a, b, row - 2, over as int),
                1 <= first <= col,
                first == 1 || first == row - bound,
                col <= last + 1 || col == first,
                last <= cols,
                last == cols || last == row + bound,
                last <= row + bound,
                forall|j: int|
                    0 <= j < col && j <= cols ==> #[trigger] current@[j] == capped(
                        a,
                        b,
                        row as int,
                        j,
                        over as int,
                    ),
                forall|j: int| col <= j <= cols ==> #[trigger] current@[j] == over,
                forall|j: int| 0 <= j < col && j <= cols ==> smallest <= #[trigger] current@[j],
                smallest <= over,
            decreases last + 1 - col,
        ))]
        while col <= last {
            proof! { lemma_cell(a, b, row as int, col as int); }
            let mut value = lower(step(one_back[col], over), step(current[col - 1], over));
            let diagonal = if left[row - 1] == right[col - 1] {
                one_back[col - 1]
            } else {
                one_back[col - 1] + 1
            };
            value = lower(value, diagonal);
            if row > 1
                && col > 1
                && left[row - 1] == right[col - 2]
                && left[row - 2] == right[col - 1]
            {
                proof! {
                    if a[row - 1] == b[col - 1] {
                        lemma_cell(a, b, row - 1, col - 1);
                    }
                }
                value = lower(value, step(two_back[col - 2], over));
            }
            current[col] = lower(value, over);
            smallest = lower(smallest, current[col]);
            col += 1;
        }
        proof! {
            assert forall|j: int| col <= j <= cols implies over == #[trigger] capped(
                a,
                b,
                row as int,
                j,
                over as int,
            ) by {
                lemma_edges(a, b, row as int, j);
            }
            assert(row_is(current@, a, b, row as int, over as int));
        }
        if usize::from(smallest) > bound {
            proof! {
                assert forall|j: int| 0 <= j <= b.len() implies #[trigger] cell(a, b, row as int, j)
                    > bound by {
                    if j < col {
                        assert(smallest <= current@[j]);
                    }
                }
                lemma_rows_stay(a, b, row as int, rows as int, bound as int);
                assert(cell(a, b, rows as int, cols as int) > bound);
                lemma_edges(a, b, rows as int, cols as int);
            }
            return false;
        }
        two_back = one_back;
        one_back = current;
        row += 1;
    }
    proof! {
        lemma_edges(a, b, rows as int, cols as int);
        assert(one_back@[cols as int] == capped(a, b, rows as int, cols as int, over as int));
    }
    usize::from(one_back[cols]) <= bound
}

/// The smaller of the two.
#[verus_spec(r => ensures r == least(one as int, other as int))]
fn lower(one: u8, other: u8) -> u8 {
    min(one, other)
}

/// One edit more than `value`, kept at `over`.
#[verus_spec(r =>
    requires
        value <= over,
    ensures
        r == least(value + 1, over as int),
)]
fn step(value: u8, over: u8) -> u8 {
    if value == over { over } else { value + 1 }
}

/// `count`, kept at `over`.
#[verus_spec(r => ensures r == least(count as int, over as int))]
fn cap(count: usize, over: u8) -> u8 {
    match u8::try_from(count) {
        Ok(count) => lower(count, over),
        Err(_) => over,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The text of ASCII bytes.
spec fn text(bytes: Seq<u8>) -> Seq<char> {
    Seq::new(bytes.len(), |i: int| bytes[i] as char)
}

/// Bytes that start with the same `head` and end with the same `tail`: what
/// lies between decides the distance.
proof fn lemma_shared_ends(a: Seq<u8>, b: Seq<u8>, head: int, tail: int)
    requires
        0 <= head,
        0 <= tail,
        head + tail <= a.len(),
        head + tail <= b.len(),
        forall|k: int| 0 <= k < head ==> a[k] == b[k],
        forall|i: int|
            a.len() - tail <= i < a.len() ==> #[trigger] a[i] == b[i + b.len() - a.len()],
    ensures
        osa(text(a), text(b)) == osa(
            text(a).subrange(head, a.len() - tail),
            text(b).subrange(head, b.len() - tail),
        ),
{
    let prefix = text(a).take(head);
    let suffix = text(a).skip(a.len() - tail);
    let x = text(a).subrange(head, a.len() - tail);
    let y = text(b).subrange(head, b.len() - tail);
    assert(text(a) =~= prefix + x + suffix);
    assert forall|k: int| 0 <= k < tail implies #[trigger] text(b)[b.len() - tail + k]
        == suffix[k] by {
        let i = a.len() - tail + k;
        assert(a[i] == b[i + b.len() - a.len()]);
    }
    assert(text(b) =~= prefix + y + suffix);
    lemma_osa_ends(prefix, x, y, suffix);
}

/// The cell of the table: the distance between the first `i` characters of
/// `a` and the first `j` of `b`.
/// Opaque: the walk knows a cell by the lemmas below, never by the recursion.
#[verifier::opaque]
spec fn cell(a: Seq<char>, b: Seq<char>, i: int, j: int) -> int {
    osa(a.take(i), b.take(j))
}

/// The edges of the table, and the cells far from its diagonal.
proof fn lemma_edges(a: Seq<char>, b: Seq<char>, i: int, j: int)
    requires
        0 <= i <= a.len(),
        0 <= j <= b.len(),
    ensures
        cell(a, b, i, j) >= i - j,
        cell(a, b, i, j) >= j - i,
        i == 0 ==> cell(a, b, i, j) == j,
        j == 0 ==> cell(a, b, i, j) == i,
        i == a.len() && j == b.len() ==> cell(a, b, i, j) == osa(a, b),
{
    reveal(cell);
    lemma_osa_gap(a.take(i), b.take(j));
    if i == a.len() && j == b.len() {
        assert(a.take(i) =~= a);
        assert(b.take(j) =~= b);
    }
}

/// The cell as the walk keeps it: `over` when it is that or more.
spec fn capped(a: Seq<char>, b: Seq<char>, i: int, j: int, over: int) -> int {
    least(cell(a, b, i, j), over)
}

/// `row` holds row `i` of the table, each value kept at `over`.
spec fn row_is(row: Seq<u8>, a: Seq<char>, b: Seq<char>, i: int, over: int) -> bool {
    forall|j: int| 0 <= j <= b.len() ==> #[trigger] row[j] == capped(a, b, i, j, over)
}

/// A cell from its neighbours: the step of the table.
proof fn lemma_cell(a: Seq<char>, b: Seq<char>, i: int, j: int)
    requires
        1 <= i <= a.len(),
        1 <= j <= b.len(),
    ensures
        ({
            let edit = least(
                least(cell(a, b, i - 1, j) + 1, cell(a, b, i, j - 1) + 1),
                cell(a, b, i - 1, j - 1) + if a[i - 1] == b[j - 1] {
                    0int
                } else {
                    1int
                },
            );
            cell(a, b, i, j) == if i >= 2 && j >= 2 && a[i - 1] != b[j - 1] && a[i - 1] == b[j - 2]
                && a[i - 2] == b[j - 1] {
                least(edit, cell(a, b, i - 2, j - 2) + 1)
            } else {
                edit
            }
        }),
{
    reveal(cell);
    let (x, y) = (a.take(i), b.take(j));
    assert(x.drop_last() =~= a.take(i - 1));
    assert(y.drop_last() =~= b.take(j - 1));
    if i >= 2 && j >= 2 {
        assert(x.drop_last().drop_last() =~= a.take(i - 2));
        assert(y.drop_last().drop_last() =~= b.take(j - 2));
    }
}

/// Past `limit` all along row `i`, so past it at column `j` of the next row: a
/// swap reaches back to the row before `i`, to a cell at most one edit below
/// one of row `i`.
proof fn lemma_next_row(a: Seq<char>, b: Seq<char>, i: int, j: int, limit: int)
    requires
        0 <= i < a.len(),
        0 <= j <= b.len(),
        forall|k: int| 0 <= k <= b.len() ==> #[trigger] cell(a, b, i, k) > limit,
    ensures
        cell(a, b, i + 1, j) > limit,
    decreases j,
{
    assert(cell(a, b, i, j) > limit);
    if j == 0 {
        lemma_edges(a, b, i, 0);
        lemma_edges(a, b, i + 1, 0);
    } else {
        lemma_next_row(a, b, i, j - 1, limit);
        assert(cell(a, b, i, j - 1) > limit);
        lemma_cell(a, b, i + 1, j);
        if i >= 1 && j >= 2 {
            lemma_cell(a, b, i, j - 1);
        }
    }
}

/// A row past `limit` throughout has no later row within it.
proof fn lemma_rows_stay(a: Seq<char>, b: Seq<char>, i: int, to: int, limit: int)
    requires
        0 <= i <= to <= a.len(),
        forall|k: int| 0 <= k <= b.len() ==> #[trigger] cell(a, b, i, k) > limit,
    ensures
        forall|k: int| 0 <= k <= b.len() ==> #[trigger] cell(a, b, to, k) > limit,
    decreases to - i,
{
    if i < to {
        assert forall|k: int| 0 <= k <= b.len() implies #[trigger] cell(a, b, i + 1, k) > limit by {
            lemma_next_row(a, b, i, k, limit);
        }
        lemma_rows_stay(a, b, i + 1, to, limit);
    }
}

/// No edit at all is the same text.
proof fn lemma_no_edit(a: Seq<char>, b: Seq<char>)
    requires
        osa(a, b) <= 0,
    ensures
        a == b,
    decreases a.len() + b.len(),
{
    lemma_osa_gap(a, b);
    if a.len() == 0 || b.len() == 0 {
        assert(a =~= b);
    } else {
        let (x, y) = (a.drop_last(), b.drop_last());
        lemma_osa_gap(x, b);
        lemma_osa_gap(a, y);
        lemma_osa_gap(x, y);
        if a.len() >= 2 && b.len() >= 2 {
            lemma_osa_gap(x.drop_last(), y.drop_last());
        }
        assert(osa(x, y) <= 0 && a.last() == b.last());
        lemma_no_edit(x, y);
        assert(a =~= x.push(a.last()));
        assert(b =~= y.push(b.last()));
    }
}

/// Between two texts that start and end differently, one edit is one character
/// against none or one, or a swapped pair.
proof fn lemma_one_edit(a: Seq<char>, b: Seq<char>)
    requires
        a.len() > 0 && b.len() > 0 ==> a[0] != b[0] && a.last() != b.last(),
    ensures
        (osa(a, b) <= 1) == ((a.len() <= 1 && b.len() <= 1) || (a.len() == 2 && b.len() == 2 && a[0]
            == b[1] && a[1] == b[0])),
{
    lemma_osa_gap(a, b);
    lemma_osa_max(a, b);
    if a.len() > 0 && b.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        let (x2, y2) = (x.drop_last(), y.drop_last());
        if a.len() == 2 && b.len() == 2 && a[0] == b[1] && a[1] == b[0] {
            assert(x2 =~= y2);
            assert(osa(x2, y2) == 0);
        }
        if osa(a, b) <= 1 && !(a.len() <= 1 && b.len() <= 1) {
            lemma_osa_gap(x, b);
            lemma_osa_gap(a, y);
            lemma_osa_gap(x, y);
            // Deleting or inserting the last character leaves no edit only
            // between two texts that start alike.
            if osa(x, b) <= 0 {
                lemma_no_edit(x, b);
                assert(x[0] == a[0]);
            }
            if osa(a, y) <= 0 {
                lemma_no_edit(a, y);
                assert(y[0] == b[0]);
            }
            if osa(x, y) <= 0 {
                lemma_no_edit(x, y);
                if x.len() > 0 {
                    assert(x[0] == a[0]);
                    assert(y[0] == b[0]);
                }
                assert(false);
            }
            assert(a.len() >= 2 && b.len() >= 2);
            lemma_osa_gap(x2, y2);
            assert(osa(x2, y2) <= 0);
            lemma_no_edit(x2, y2);
            if x2.len() > 0 {
                assert(x2[0] == a[0]);
                assert(y2[0] == b[0]);
            }
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    #![expect(
        clippy::string_slice,
        reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
    )]

    use super::{BOUNDED_MAX, bounded_osa, within};
    use crate::catalog::Catalog;

    #[test]
    fn within_is_the_distance_at_most_the_limit() {
        let fields: Vec<&str> = Catalog::cached()
            .fields
            .iter()
            .map(|f| f.name.as_str())
            .collect();
        for (i, (parent, name)) in crate::tests::misspellings().iter().enumerate() {
            // The name it came from, and a stride of the fields: all of them would be quadratic.
            let others = fields.iter().skip(i % 7).step_by(7).copied();
            for field in std::iter::once(parent.as_str()).chain(others) {
                for limit in [1, 2] {
                    assert_eq!(
                        within(field, name, limit),
                        strsim::osa_distance(field, name) <= limit,
                        "{field:?} {name:?} {limit}"
                    );
                }
            }
        }
        // Remainders too long for the stack's table are measured by `strsim`, with the same answer.
        let long = format!("{}{}", "a".repeat(30), "b".repeat(30));
        for (other, limit) in [
            (format!("x{}y", &long[1..long.len() - 1]), 2),
            (format!("x{}y", &long[1..long.len() - 1]), 1),
            (format!("{}c{}", &long[..20], &long[21..]), 2),
            (format!("{}cc{}", &long[..20], &long[22..]), 2),
            (format!("{}ccc{}", &long[..20], &long[23..]), 2),
        ] {
            assert_eq!(
                within(&long, &other, limit),
                strsim::osa_distance(&long, &other) <= limit,
                "{other:?} {limit}"
            );
        }
        // The edges of the screen: a transposition is one edit, two a pair apart.
        assert!(within("abcd", "abdc", 1));
        assert!(!within("abcd", "badc", 1));
        assert!(within("abcd", "badc", 2));
        assert!(!within("abcdef", "badcfe", 2));
        assert!(within("ab", "ab", 1));
    }

    /// Every pair of short texts over three characters: each way a swap, an insertion, a deletion
    /// and a substitution can follow one another, where a row of the table is past the limit
    /// included.
    #[test]
    fn within_agrees_with_the_distance_on_every_short_pair() {
        let mut texts = vec![String::new()];
        let mut from = 0;
        for _ in 0..5 {
            let to = texts.len();
            for at in from..to {
                for c in ['a', 'b', 'c'] {
                    texts.push(format!("{}{c}", texts[at]));
                }
            }
            from = to;
        }
        for one in &texts {
            for other in &texts {
                let distance = strsim::osa_distance(one, other);
                for limit in [0, 1, 2, 3, usize::MAX] {
                    assert_eq!(
                        within(one, other, limit),
                        distance <= limit,
                        "{one:?} {other:?} {limit}"
                    );
                }
            }
        }
    }

    /// A limit no distance reaches is within it: the table's `limit + 1` overflowed on the
    /// largest one.
    #[test]
    fn the_largest_limit_holds_every_distance() {
        assert!(within("abc", "xyz", usize::MAX));
        assert!(within("abc", "xyz", 300));
        assert!(!within("abc", "xyz", 2));
    }

    /// The longest remainders the table is for are measured in it.
    #[test]
    fn a_remainder_of_the_longest_length_fits_the_table() {
        let left = [b'a'; BOUNDED_MAX];
        let mut right = left;
        assert!(bounded_osa(&left, &right, 2));
        right[0] = b'b';
        right[20] = b'b';
        assert!(bounded_osa(&left, &right, 2));
        right[40] = b'b';
        assert!(!bounded_osa(&left, &right, 2));
    }
}
