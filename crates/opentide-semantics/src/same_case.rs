//! Two spellings that the reader of patterns reads as one (specs/mir.md, "Regular
//! expressions", "What is read").
//!
//! - `(?i)p` under `exact` is `p` under `simple`: RE2's `(?i)` is simple case
//!   folding (`(?i)` is `ascii` only in `java`), and a flag group without a colon
//!   stands for no node of the tree.
//! - `\A` before a pattern is `^` before it, where `m` is not set: `\A` is the
//!   start of the text, and so is `^` without `m`. Under `m` they are two: `^`
//!   is also behind each line end, so `^b` matches the `b` of `"a\nb"` and `\Ab`
//!   does not.
//!
//! Both rest on `shifted`: a text read from a place on is read as the text
//! behind that place is.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::anchors::{entries, lemma_unquoted_head, no_met, reader_flags};
#[cfg(verus_keep_ghost)]
use crate::pattern::{Part, Tree, among};
#[cfg(verus_keep_ghost)]
use crate::perl::*;
#[cfg(verus_keep_ghost)]
use crate::shifted::*;
#[cfg(verus_keep_ghost)]
use crate::text::{Asks, read_pattern, regex_matches};
use crate::value::Text;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};

verus! {

/// What `alternatives` makes of the row it starts with, read from the start.
pub open spec fn alt_after(d: Dialect, q: Quoted, r: Option<(Tree, nat, Flags, Met)>) -> Option<
    (Tree, nat, Met),
> {
    match r {
        None => None,
        Some((a, j, g, m)) => if at(q, j) != Some('|') {
            Some((a, j, m))
        } else {
            match alternatives(d, q, j + 1, g, m) {
                Some((b, k, m2)) => Some((Tree::Either(Box::new(a), Box::new(b)), k, m2)),
                None => None,
            }
        },
    }
}

/// A row, and what it ends behind, `k` places further on.
pub open spec fn up_row(r: Option<(Tree, nat, Flags, Met)>, k: nat) -> Option<
    (Tree, nat, Flags, Met),
> {
    match r {
        Some((t, j, g, m)) => Some((t, (j + k) as nat, g, m)),
        None => None,
    }
}

/// The same of what `alternatives` gives.
pub open spec fn up_alt(r: Option<(Tree, nat, Met)>, k: nat) -> Option<(Tree, nat, Met)> {
    match r {
        Some((t, j, m)) => Some((t, (j + k) as nat, m)),
        None => None,
    }
}

/// Alternatives that start with a row read `k` places further on.
pub proof fn lemma_alt_via_row(
    d: Dialect,
    pq: Quoted,
    q: Quoted,
    k: nat,
    f: Flags,
    met: Met,
    r: Option<(Tree, nat, Flags, Met)>,
)
    requires
        like(pq, q, k),
        row(d, pq, 0, f, met, true) == up_row(r, k),
    ensures
        alternatives(d, pq, 0, f, met) == up_alt(alt_after(d, q, r), k),
{
    alternatives_is(d, pq, 0, f, met);
    if let Some((a, j, g, m)) = r {
        lemma_at_eq(pq, q, k, j);
        if at(q, j) == Some('|') {
            shift_alternatives(d, pq, q, k, j + 1, g, m);
        }
    }
}

/// A flag group `(?i)` stands for no node: what follows it is read under
/// `simple`, `k` places further on.
pub proof fn lemma_flag_group(d: Dialect, pq: Quoted, q: Quoted, f: Flags, met: Met)
    requires
        !(d is Java),
        like(pq, q, 4),
        at(pq, 0) == Some('('),
        at(pq, 1) == Some('?'),
        at(pq, 2) == Some('i'),
        at(pq, 3) == Some(')'),
    ensures
        alternatives(d, pq, 0, f, met) == up_alt(
            alternatives(d, q, 0, Flags { case: Case::Simple, ..f }, met),
            4,
        ),
{
    let g = Flags { case: Case::Simple, ..f };
    reveal(among);
    row_is(d, pq, 0, f, met, true);
    assert(passed(d, pq, 0, f) == Some(0nat));
    assert(starts_flags(pq, 0));
    assert(flags(d, pq, 3, g, true, true) == Some((g, 3nat)));
    assert(flags(d, pq, 2, f, true, false) == Some((g, 3nat)));
    shift_row(d, pq, q, 4, 0, g, met, true);
    assert(row(d, pq, 0, f, met, true) == row(d, pq, 4, g, met, true));
    lemma_alt_via_row(d, pq, q, 4, f, met, row(d, q, 0, g, met, true));
    alternatives_is(d, q, 0, g, met);
}

/// (c) For the reader, `(?i)p` under any letter case is `p` under `simple`, in
/// every dialect but `java`.
pub proof fn lemma_read_flag(d: Dialect, p: Text, f: Flags, seen: bool)
    requires
        !(d is Java),
        d is Re2 || d is Kusto || d is Pcre || d is Rust,
    ensures
        read_perl(d, "(?i)"@ + p, f, seen) == read_perl(
            d,
            p,
            Flags { case: Case::Simple, ..f },
            seen,
        ),
{
    reveal_strlit("(?i)");
    let h = "(?i)"@;
    assert(h =~= seq!['(', '?', 'i', ')']);
    assert forall|i: int| 0 <= i < h.len() implies h[i] != '\\' by {}
    lemma_unquoted_head(d, h, p);
    if let Some(r) = unquoted(d, p, false) {
        let pq = entries(h) + r;
        assert(like(pq, r, 4)) by {
            assert forall|j: int| 0 <= j < r.len() implies pq[j + 4] == #[trigger] r[j] by {}
        }
        assert(at(pq, 0) == Some('('));
        assert(at(pq, 1) == Some('?'));
        assert(at(pq, 2) == Some('i'));
        assert(at(pq, 3) == Some(')'));
        lemma_flag_group(d, pq, r, f, no_met());
    }
}

/// `\A` and `^` are the same place where `m` is not set: the reader reads what
/// follows from places that are `k` apart.
pub proof fn lemma_escape_a(d: Dialect, pa: Quoted, pc: Quoted, u: Quoted, f: Flags, met: Met)
    requires
        d is Re2,
        !f.lines,
        like(pa, u, 2),
        like(pc, u, 1),
        at(pa, 0) == Some('\\'),
        at(pa, 1) == Some('A'),
        at(pc, 0) == Some('^'),
    ensures
        alternatives(d, pa, 0, f, met) == up_alt(
            alt_after(d, u, then(d, u, 0, f, met, Tree::At(crate::pattern::Place::Start))),
            2,
        ),
        alternatives(d, pc, 0, f, met) == up_alt(
            alt_after(d, u, then(d, u, 0, f, met, Tree::At(crate::pattern::Place::Start))),
            1,
        ),
{
    let start = Tree::At(crate::pattern::Place::Start);
    reveal(among);
    row_is(d, pa, 0, f, met, true);
    row_is(d, pc, 0, f, met, true);
    part_is(d, pa, 0, f, met);
    part_is(d, pc, 0, f, met);
    assert(passed(d, pa, 0, f) == Some(0nat));
    assert(passed(d, pc, 0, f) == Some(0nat));
    assert(!starts_flags(pa, 0));
    assert(!starts_flags(pc, 0));
    assert(set_escape(d, pa, 1, f) == Some(None::<(Part, nat)>));
    assert(escape(d, pa, 1, f, met) == Some((start, 2nat, met)));
    assert(item(d, pa, 0, f, met) == Some((start, 2nat, met)));
    assert(item(d, pc, 0, f, met) == Some((start, 1nat, met)));
    shift_then(d, pa, u, 2, 0, f, met, start);
    shift_then(d, pc, u, 1, 0, f, met, start);
    lemma_alt_via_row(d, pa, u, 2, f, met, then(d, u, 0, f, met, start));
    lemma_alt_via_row(d, pc, u, 1, f, met, then(d, u, 0, f, met, start));
}

/// What `\Q…\E` makes of a text that starts with `\A`.
proof fn lemma_unquoted_escape_a(r: Text)
    ensures
        unquoted(Dialect::Re2, seq!['\\', 'A'] + r, false) == match unquoted(
            Dialect::Re2,
            r,
            false,
        ) {
            Some(x) => Some(seq![('\\', false), ('A', false)] + x),
            None => None,
        },
{
    let w = seq!['\\', 'A'] + r;
    assert(w.skip(2) =~= r);
    assert(w[0] == '\\');
    assert(w[1] == 'A');
    if let Some(x) = unquoted(Dialect::Re2, r, false) {
        assert(seq![(w[0], false), (w[1], false)] =~= seq![('\\', false), ('A', false)]);
    }
}

/// (c) For the reader, `\A` before a text is `^` before it, where `m` is not set.
pub proof fn lemma_read_escape_a(r: Text, f: Flags, seen: bool)
    requires
        !f.lines,
    ensures
        read_perl(Dialect::Re2, seq!['\\', 'A'] + r, f, seen) == read_perl(
            Dialect::Re2,
            seq!['^'] + r,
            f,
            seen,
        ),
{
    let d = Dialect::Re2;
    lemma_unquoted_escape_a(r);
    let h = seq!['^'];
    assert forall|i: int| 0 <= i < h.len() implies h[i] != '\\' by {}
    lemma_unquoted_head(d, h, r);
    if let Some(u) = unquoted(d, r, false) {
        let pa = seq![('\\', false), ('A', false)] + u;
        let pc = entries(h) + u;
        assert(entries(h) =~= seq![('^', false)]);
        assert(like(pa, u, 2)) by {
            assert forall|j: int| 0 <= j < u.len() implies pa[j + 2] == #[trigger] u[j] by {}
        }
        assert(like(pc, u, 1)) by {
            assert forall|j: int| 0 <= j < u.len() implies pc[j + 1] == #[trigger] u[j] by {}
        }
        lemma_escape_a(d, pa, pc, u, f, no_met());
    }
}

/// (c) `(?i)` before a text, and that text where the letter case is `simple`, match
/// alike, in every dialect but `java`.
pub proof fn lemma_regex_flag_in(d: Dialect, p: Text, flags: Text, asks: Asks, s: Text)
    requires
        d is Re2 || d is Kusto || d is Pcre || d is Rust,
    ensures
        regex_matches(d, "(?i)"@ + p, flags, Case::Exact, asks, s) == regex_matches(
            d,
            p,
            flags,
            Case::Simple,
            asks,
            s,
        ),
{
    reveal(read_pattern);
    reveal(regex_matches);
    let f = reader_flags(flags, Case::Exact);
    assert(reader_flags(flags, Case::Simple) == Flags { case: Case::Simple, ..f });
    lemma_read_flag(d, p, f, asks is First || asks is Groups);
}

/// (c) For the reader, `(?i)` before a text, and that text, are read alike where
/// the letter case of the second is `simple`.
pub proof fn lemma_regex_flag(p: Text, flags: Text, asks: Asks, s: Text)
    ensures
        read_pattern(Dialect::Re2, "(?i)"@ + p, flags, Case::Exact, asks) == read_pattern(
            Dialect::Re2,
            p,
            flags,
            Case::Simple,
            asks,
        ),
        regex_matches(Dialect::Re2, "(?i)"@ + p, flags, Case::Exact, asks, s) == regex_matches(
            Dialect::Re2,
            p,
            flags,
            Case::Simple,
            asks,
            s,
        ),
{
    reveal(read_pattern);
    reveal(regex_matches);
    let f = reader_flags(flags, Case::Exact);
    assert(reader_flags(flags, Case::Simple) == Flags { case: Case::Simple, ..f });
    lemma_read_flag(Dialect::Re2, p, f, asks is First || asks is Groups);
}

/// (c) And `\A` before a text, and `^` before it, where `m` is not a flag.
pub proof fn lemma_regex_escape_a(r: Text, flags: Text, case: Case, asks: Asks, s: Text)
    requires
        !flags.contains('m'),
    ensures
        read_pattern(Dialect::Re2, "\\A"@ + r, flags, case, asks) == read_pattern(
            Dialect::Re2,
            "^"@ + r,
            flags,
            case,
            asks,
        ),
        regex_matches(Dialect::Re2, "\\A"@ + r, flags, case, asks, s) == regex_matches(
            Dialect::Re2,
            "^"@ + r,
            flags,
            case,
            asks,
            s,
        ),
{
    reveal(read_pattern);
    reveal(regex_matches);
    reveal_strlit("\\A");
    reveal_strlit("^");
    assert("\\A"@ =~= seq!['\\', 'A']);
    assert("^"@ =~= seq!['^']);
    let f = reader_flags(flags, case);
    assert(!f.lines);
    lemma_read_escape_a(r, f, asks is First || asks is Groups);
}

} // verus!
