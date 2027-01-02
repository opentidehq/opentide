//! A `regex` of Falco, which is a POSIX pattern of RE2, as a module has it:
//! the parts that [`meaning::posix_regex`](super::meaning::posix_regex) is made
//! of, and what follows from them.
//!
//! RE2 reads a pattern as items, each with the quantifiers after it. An item is
//! a character, an escape, a class or a group.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::posix_regex;

verus! {

/// Where the first `c` of a text is; its length where it has none.
pub open spec fn first_of(t: Text, c: char) -> nat
    decreases t.len(),
{
    if t.len() == 0 || t[0] == c {
        0
    } else {
        1 + first_of(t.skip(1), c)
    }
}

/// Whether a character is a digit, `0` to `9`.
pub open spec fn is_digit(c: char) -> bool {
    '0' <= c <= '9'
}

/// Whether a character is an octal digit, `0` to `7`.
pub open spec fn is_octal(c: char) -> bool {
    '0' <= c <= '7'
}

/// Whether a character is a hexadecimal digit, its letters in either case.
pub open spec fn is_hex(c: char) -> bool {
    is_digit(c) || 'a' <= c <= 'f' || 'A' <= c <= 'F'
}

/// A count of a repetition. RE2 takes no leading zero and no more than nine
/// digits: `{01}` and `{1000000000}` are characters.
pub open spec fn is_count(t: Text) -> bool {
    &&& 0 < t.len() <= 9
    &&& forall|i: int| 0 <= i < t.len() ==> is_digit(#[trigger] t[i])
    &&& t[0] == '0' ==> t.len() == 1
}

/// What stands between `{` and `}`: `n`, `n,` or `n,m`.
pub open spec fn is_bounds(t: Text) -> bool {
    let comma = first_of(t, ',') as int;
    &&& is_count(t.take(comma))
    &&& comma + 1 >= t.len() || is_count(t.skip(comma + 1))
}

/// The length of the quantifier at the head of a text, 0 where there is none.
pub open spec fn quantifier(p: Text) -> nat {
    if p.len() == 0 {
        0
    } else if p[0] == '*' || p[0] == '+' || p[0] == '?' {
        1
    } else if p[0] == '{' {
        let end = first_of(p.skip(1), '}') as int;
        if end + 1 < p.len() && is_bounds(p.subrange(1, 1 + end)) {
            (end + 2) as nat
        } else {
            0
        }
    } else {
        0
    }
}

/// Whether the POSIX mode takes a `\` before `c`. It refuses a Perl or a
/// Unicode class, a boundary and a back reference.
pub open spec fn escapes(c: char, then_octal: bool) -> bool {
    ||| '1' <= c <= '7' && then_octal
    ||| !(is_digit(c) || 'a' <= c <= 'z' || 'A' <= c <= 'Z')
    ||| c == '0' || c == 'a' || c == 'f' || c == 'n' || c == 'r' || c == 't' || c == 'v' || c == 'x'
}

/// How many hexadecimal digits a text starts with.
pub open spec fn hex_digits(t: Text) -> nat
    decreases t.len(),
{
    if t.len() == 0 || !is_hex(t[0]) {
        0
    } else {
        1 + hex_digits(t.skip(1))
    }
}

/// The length of the escape at the head of a text, which starts with `\`: up
/// to three octal digits, `\xhh`, `\x{h...}` or one character.
pub open spec fn escape_len(p: Text) -> Option<nat> {
    if p.len() < 2 || !escapes(p[1], p.len() > 2 && is_octal(p[2])) {
        None
    } else if is_octal(p[1]) {
        Some(
            if p.len() > 2 && is_octal(p[2]) {
                if p.len() > 3 && is_octal(p[3]) {
                    4
                } else {
                    3
                }
            } else {
                2
            },
        )
    } else if p[1] == 'x' && p.len() > 2 && p[2] == '{' {
        let digits = hex_digits(p.skip(3)) as int;
        Some(
            if digits > 0 && 3 + digits < p.len() && p[3 + digits] == '}' {
                (digits + 4) as nat
            } else {
                2
            },
        )
    } else if p[1] == 'x' && p.len() > 3 && is_hex(p[2]) && is_hex(p[3]) {
        Some(4)
    } else {
        Some(2)
    }
}

/// Where the first `:]` of a text is.
pub open spec fn name_end(t: Text) -> Option<nat>
    decreases t.len(),
{
    if t.len() < 2 {
        None
    } else if t[0] == ':' && t[1] == ']' {
        Some(0)
    } else {
        match name_end(t.skip(1)) {
            Some(n) => Some(n + 1),
            None => None,
        }
    }
}

/// A length with `by` more characters before it; none where there is no length.
pub open spec fn longer(by: nat, of: Option<nat>) -> Option<nat> {
    match of {
        Some(n) => Some(by + n),
        None => None,
    }
}

/// The length of one character of a class: an escape or any other.
pub open spec fn char_len(p: Text) -> Option<nat> {
    if p.len() == 0 {
        None
    } else if p[0] == '\\' {
        escape_len(p)
    } else {
        Some(1)
    }
}

/// The length of a member of a class that is no named class: a character, or a
/// range such as `a-z`.
pub open spec fn range_len(p: Text) -> Option<nat> {
    match char_len(p) {
        Some(low) => if low + 1 < p.len() && p[low as int] == '-' && p[low + 1int] != ']' {
            longer(low + 1, char_len(p.skip(low + 1int)))
        } else {
            Some(low)
        },
        None => None,
    }
}

/// The length of the rest of a class, its `]` included. The `first` member may
/// be a `]`. A `-` where a member starts is a character only in the first one or
/// before the `]`: `[a-z-_]` is refused.
pub open spec fn members_len(p: Text, first: bool) -> Option<nat>
    decreases p.len(),
{
    if p.len() == 0 {
        None
    } else if p[0] == ']' && !first {
        Some(1)
    } else if p[0] == '-' && !first && !(p.len() > 1 && p[1] == ']') {
        None
    } else if p[0] == '[' && p.len() > 1 && p[1] == ':' && name_end(p.skip(2)) is Some && name_end(
        p.skip(2),
    )->0 + 4 <= p.len() {
        // A named class, such as `[:alpha:]`.
        let named = name_end(p.skip(2))->0 + 4;
        longer(named, members_len(p.skip(named as int), false))
    } else {
        match range_len(p) {
            Some(n) => if 0 < n <= p.len() {
                longer(n, members_len(p.skip(n as int), false))
            } else {
                None
            },
            None => None,
        }
    }
}

/// The length of the item at the head of a text that is no group.
pub open spec fn item_len(p: Text) -> Option<nat> {
    if p.len() > 0 && p[0] == '\\' {
        escape_len(p)
    } else if p.len() > 0 && p[0] == '[' {
        let open: nat = if p.len() > 1 && p[1] == '^' {
            2
        } else {
            1
        };
        longer(open, members_len(p.skip(open as int), true))
    } else {
        Some(1)
    }
}

/// An item as written so far, whose last quantifier is `last`, with the
/// quantifiers at the head of `p`; and what is left of `p`. RE2 joins two
/// quantifiers of one character, where the same one stays and two different
/// ones are `*`. Any other one is put around all there is.
pub open spec fn stacked(written: Text, last: Text, p: Text) -> (Text, Text)
    decreases p.len(),
{
    let n = quantifier(p) as int;
    if n == 0 || n > p.len() {
        (written, p)
    } else if last.len() == 1 && n == 1 {
        if p.take(n) == last {
            stacked(written, last, p.skip(n))
        } else {
            stacked(written.drop_last().push('*'), seq!['*'], p.skip(n))
        }
    } else {
        stacked(seq!['(', '?', ':'] + written + seq![')'] + p.take(n), p.take(n), p.skip(n))
    }
}

/// An item with the quantifiers at the head of `p`, and what is left of `p`.
pub open spec fn quantified(item: Text, p: Text) -> (Text, Text) {
    let n = quantifier(p) as int;
    if n == 0 || n > p.len() {
        (item, p)
    } else {
        stacked(item + p.take(n), p.take(n), p.skip(n))
    }
}

/// Something written before what is read next.
pub open spec fn after(before: Text, of: Option<(Text, Text)>) -> Option<(Text, Text)> {
    match of {
        Some((written, rest)) => Some((before + written, rest)),
        None => None,
    }
}

/// The items and the `|` up to the end or to the `)` of a group, as written,
/// and what is left; `None` where RE2 refuses.
pub open spec fn level(p: Text) -> Option<(Text, Text)>
    decreases p.len(), 1int,
{
    if p.len() == 0 || p[0] == ')' {
        Some((Seq::empty(), p))
    } else if p[0] == '|' {
        after(seq!['|'], level(p.skip(1)))
    } else {
        match item(p) {
            Some((written, rest)) => if rest.len() < p.len() {
                after(written, level(rest))
            } else {
                None
            },
            None => None,
        }
    }
}

/// The item at the head of a text with its quantifiers, and what is left. A
/// quantifier has nothing to repeat here, and `(?` is no part of POSIX.
pub open spec fn item(p: Text) -> Option<(Text, Text)>
    decreases p.len(), 0int,
{
    if p.len() == 0 || quantifier(p) > 0 {
        None
    } else if p[0] == '(' {
        if p.len() > 1 && p[1] == '?' {
            None
        } else {
            match level(p.skip(1)) {
                Some((inner, rest)) => if 0 < rest.len() <= p.len() {
                    Some(quantified(seq!['('] + inner + seq![')'], rest.skip(1)))
                } else {
                    None
                },
                None => None,
            }
        }
    } else {
        match item_len(p) {
            Some(n) => if 0 < n <= p.len() {
                Some(quantified(p.take(n as int), p.skip(n as int)))
            } else {
                None
            },
            None => None,
        }
    }
}

// What the proof of `of_posix` reads: the same, with the groups that are open.
/// What a pattern comes to where `made` is written, `p` is left to read and the
/// groups that are open start at `open` in `made`.
pub(super) open spec fn resume(open: Seq<usize>, made: Text, p: Text) -> Option<Text>
    decreases open.len(),
{
    match level(p) {
        None => None,
        Some((written, rest)) => if open.len() == 0 {
            if rest.len() == 0 {
                Some(made + written)
            } else {
                None
            }
        } else if rest.len() == 0 {
            None
        } else {
            let (group, more) = quantified(
                made.skip(open.last() as int) + written + seq![')'],
                rest.skip(1),
            );
            resume(open.drop_last(), made.take(open.last() as int) + group, more)
        },
    }
}

/// Whether every group that is open starts inside what is written.
pub(super) open spec fn within(open: Seq<usize>, made: Text) -> bool {
    forall|k: int| 0 <= k < open.len() ==> (#[trigger] open[k]) < made.len()
}

proof fn lemma_stacked_rest(written: Text, last: Text, p: Text)
    ensures
        stacked(written, last, p).1.len() <= p.len(),
    decreases p.len(),
{
    let n = quantifier(p) as int;
    if n == 0 || n > p.len() {
    } else if last.len() == 1 && n == 1 {
        lemma_stacked_rest(written, last, p.skip(n));
        lemma_stacked_rest(written.drop_last().push('*'), seq!['*'], p.skip(n));
    } else {
        lemma_stacked_rest(
            seq!['(', '?', ':'] + written + seq![')'] + p.take(n),
            p.take(n),
            p.skip(n),
        );
    }
}

proof fn lemma_quantified_rest(of: Text, p: Text)
    ensures
        quantified(of, p).1.len() <= p.len(),
{
    let n = quantifier(p) as int;
    if !(n == 0 || n > p.len()) {
        lemma_stacked_rest(of + p.take(n), p.take(n), p.skip(n));
    }
}

/// A level ends at the end or at a `)`, and an item takes something.
proof fn lemma_level_rest(p: Text)
    ensures
        level(p) matches Some((_, rest)) ==> rest.len() <= p.len() && (rest.len() == 0 || rest[0]
            == ')'),
    decreases p.len(), 1int,
{
    if p.len() == 0 || p[0] == ')' {
    } else if p[0] == '|' {
        lemma_level_rest(p.skip(1));
    } else {
        lemma_item_rest(p);
        match item(p) {
            Some((_, rest)) => if rest.len() < p.len() {
                lemma_level_rest(rest);
            },
            None => {},
        }
    }
}

proof fn lemma_item_rest(p: Text)
    ensures
        item(p) matches Some((_, rest)) ==> rest.len() < p.len(),
    decreases p.len(), 0int,
{
    if p.len() == 0 || quantifier(p) > 0 {
    } else if p[0] == '(' {
        if !(p.len() > 1 && p[1] == '?') {
            lemma_level_rest(p.skip(1));
            match level(p.skip(1)) {
                Some((inner, rest)) => if 0 < rest.len() <= p.len() {
                    lemma_quantified_rest(seq!['('] + inner + seq![')'], rest.skip(1));
                },
                None => {},
            }
        }
    } else {
        match item_len(p) {
            Some(n) => if 0 < n <= p.len() {
                lemma_quantified_rest(p.take(n as int), p.skip(n as int));
            },
            None => {},
        }
    }
}

/// What is read first can be written first.
pub(super) proof fn lemma_resume_after(
    open: Seq<usize>,
    made: Text,
    before: Text,
    p: Text,
    rest: Text,
)
    requires
        level(p) == after(before, level(rest)),
        within(open, made),
    ensures
        resume(open, made, p) == resume(open, made + before, rest),
{
    match level(rest) {
        None => {},
        Some((written, more)) => {
            assert(made + (before + written) =~= made + before + written);
            if open.len() > 0 {
                let at = open.last() as int;
                assert(open[open.len() - 1] < made.len());
                assert(made.skip(at) + (before + written) =~= (made + before).skip(at) + written);
                assert(made.take(at) =~= (made + before).take(at));
            }
        },
    }
}

/// An item and its quantifiers are written as `item` says.
pub(super) proof fn lemma_resume_item(open: Seq<usize>, made: Text, p: Text)
    requires
        p.len() > 0,
        p[0] != '|',
        p[0] != ')',
        within(open, made),
    ensures
        item(p) matches Some((written, rest)) ==> resume(open, made, p) == resume(
            open,
            made + written,
            rest,
        ),
        item(p) is None ==> resume(open, made, p) is None,
{
    lemma_item_rest(p);
    match item(p) {
        Some((written, rest)) => {
            lemma_resume_after(open, made, written, p, rest);
        },
        None => {},
    }
}

/// A `(` opens a group.
pub(super) proof fn lemma_resume_group(open: Seq<usize>, made: Text, p: Text, at: usize)
    requires
        p.len() > 0,
        p[0] == '(',
        !(p.len() > 1 && p[1] == '?'),
        at == made.len(),
        within(open, made),
    ensures
        resume(open, made, p) == resume(open.push(at), made.push('('), p.skip(1)),
{
    let inner = p.skip(1);
    lemma_level_rest(inner);
    assert(quantifier(p) == 0);
    assert(open.push(at).drop_last() =~= open);
    assert(made.push('(').take(at as int) =~= made);
    assert(made.push('(').skip(at as int) =~= seq!['(']);
    match level(inner) {
        None => {},
        Some((written, rest)) => {
            if rest.len() > 0 {
                let (group, more) = quantified(seq!['('] + written + seq![')'], rest.skip(1));
                assert(item(p) == Some((group, more)));
                lemma_resume_item(open, made, p);
            }
        },
    }
}

// A guard on the definition.
/// Whether no quantifier follows a quantifier.
pub open spec fn once(p: Text) -> bool
    decreases p.len(),
{
    if p.len() == 0 {
        true
    } else if quantifier(p) > 0 {
        let n = quantifier(p) as int;
        n <= p.len() && quantifier(p.skip(n)) == 0 && once(p.skip(n))
    } else {
        match item_len(p) {
            Some(n) => 0 < n <= p.len() ==> once(p.skip(n as int)),
            None => true,
        }
    }
}

proof fn lemma_quantified_once(of: Text, p: Text)
    requires
        once(p),
    ensures
        ({
            let (written, rest) = quantified(of, p);
            written + rest == of + p && once(rest)
        }),
{
    let n = quantifier(p) as int;
    if n > 0 {
        assert(stacked(of + p.take(n), p.take(n), p.skip(n)) == (of + p.take(n), p.skip(n)));
        assert(of + p.take(n) + p.skip(n) =~= of + p);
    }
}

proof fn lemma_level_once(p: Text)
    requires
        once(p),
    ensures
        level(p) matches Some((written, rest)) ==> written + rest == p && once(rest),
    decreases p.len(), 1int,
{
    if p.len() == 0 || p[0] == ')' {
        assert(Seq::<char>::empty() + p =~= p);
    } else if p[0] == '|' {
        assert(quantifier(p) == 0);
        assert(item_len(p) == Some(1nat));
        lemma_level_once(p.skip(1));
        match level(p.skip(1)) {
            Some((written, rest)) => {
                assert(seq!['|'] + written + rest =~= seq!['|'] + (written + rest));
                assert(seq!['|'] + p.skip(1) =~= p);
            },
            None => {},
        }
    } else {
        lemma_item_once(p);
        match item(p) {
            Some((first, more)) => if more.len() < p.len() {
                lemma_level_once(more);
                match level(more) {
                    Some((written, rest)) => {
                        assert(first + written + rest =~= first + (written + rest));
                    },
                    None => {},
                }
            },
            None => {},
        }
    }
}

proof fn lemma_item_once(p: Text)
    requires
        once(p),
    ensures
        item(p) matches Some((written, rest)) ==> written + rest == p && once(rest),
    decreases p.len(), 0int,
{
    if p.len() == 0 || quantifier(p) > 0 {
    } else if p[0] == '(' {
        if !(p.len() > 1 && p[1] == '?') {
            assert(item_len(p) == Some(1nat));
            let inner = p.skip(1);
            lemma_level_once(inner);
            lemma_level_rest(inner);
            match level(inner) {
                Some((written, rest)) => if 0 < rest.len() <= p.len() {
                    let group = seq!['('] + written + seq![')'];
                    assert(rest[0] == ')');
                    assert(quantifier(rest) == 0);
                    assert(item_len(rest) == Some(1nat));
                    lemma_quantified_once(group, rest.skip(1));
                    assert(group + rest.skip(1) =~= seq!['('] + (written + rest));
                    assert(seq!['('] + inner =~= p);
                },
                None => {},
            }
        }
    } else {
        match item_len(p) {
            Some(n) => if 0 < n <= p.len() {
                lemma_quantified_once(p.take(n as int), p.skip(n as int));
                assert(p.take(n as int) + p.skip(n as int) =~= p);
            },
            None => {},
        }
    }
}

/// A pattern where no quantifier follows another, and that is not refused, is
/// written as itself.
pub proof fn lemma_written_as_it_is(p: Text)
    requires
        once(p),
        posix_regex(p) is Some,
    ensures
        posix_regex(p) == Some(p),
{
    lemma_level_once(p);
    match level(p) {
        Some((written, rest)) => {
            assert(written + rest =~= written);
        },
        None => {},
    }
}

} // verus!
