//! Where a nested block comment ends, as Elasticsearch's lexers end it (EQL
//! and ES|QL), proved with Verus (`.agents/skills/verus/SKILL.md`).
//!
//! The rule is `'/*' (BLOCK_COMMENT | .)*? '*/'`: an inner `/*` may open a
//! nested comment or be plain text, and an inner `*/` closes the innermost
//! level. ANTLR tries to close, then to open, then plain text, and keeps the
//! first reading in that order that closes the outermost comment
//! (`opentide_spec::comment_end`, the rule read by all its readings).
//!
//! A comment can still close exactly while as many `*/` follow as it is deep,
//! so that reading takes every `*/`, and takes a `/*` only when enough `*/`
//! are left to close one level more. That is one pass with no stack, whatever
//! the depth: [`nested_comment_end`], given a count of the `*/` left
//! ([`Closes`]) that a lexer takes once for its source.

#[cfg(verus_keep_ghost)]
use opentide_spec::{
    CommentReading, Work, comment_end, comment_run, comment_step, paid, push_reading,
};
use vstd::prelude::*;

/// The `*/` of a source from an offset on: counted once, then only moved
/// forward.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Closes {
    /// The offset counted from, once taken.
    from: usize,
    /// The `*/` that start at or after `from`.
    count: usize,
    taken: bool,
    /// The bytes read (ghost: a lexer's work bound).
    #[cfg(verus_keep_ghost_body)]
    reads: Ghost<int>,
}

impl Default for Closes {
    fn default() -> Self {
        Self::new()
    }
}

#[verus_verify]
impl Closes {
    /// Nothing counted yet.
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>| #[trigger] r.wf(b),
            r.at() == 0,
            forall|n: int| (#[trigger] r.work(n)).front == 0 && r.work(n).reads == 0,
    )]
    pub fn new() -> Self {
        proof_with! { reads: Ghost(0) }
        Closes {
            from: 0,
            count: 0,
            taken: false,
        }
    }

    /// The `*/` that start at or after `at`, counted from there the first
    /// time and then by the ones passed since.
    #[verus_spec(r =>
        requires
            old(self).wf(b@),
            at <= b@.len(),
        ensures
            final(self).wf(b@),
            final(self).at() == at,
            r == stars_left(b@, at as int),
            old(self).at() <= at ==> paid(
                0,
                old(self).work(b@.len() as int),
                final(self).work(b@.len() as int),
                0,
                0,
            ),
    )]
    fn count_from(&mut self, b: &[u8], at: usize) -> usize {
        let len = b.len();
        let (mut j, mut n);
        if self.taken && self.from <= at {
            j = self.from;
            n = self.count;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == b@.len(),
                    old(self).at() <= j <= at <= len,
                    0 <= old(self).reads@,
                    n == stars_left(b@, j as int),
                    self.reads@ == old(self).reads@ + (j - old(self).at()),
                decreases at - j,
            ))]
            while j < at {
                proof! { self.reads = Ghost(self.reads@ + 1); }
                if is_star_slash(b, j) {
                    n -= 1;
                }
                j += 1;
            }
        } else {
            j = at;
            n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == b@.len(),
                    at <= j <= len,
                    n <= j - at,
                    0 <= old(self).reads@,
                    n + stars_left(b@, j as int) == stars_left(b@, at as int),
                    self.reads@ == old(self).reads@ + (j - at),
                decreases len - j,
            ))]
            while j < len {
                proof! { self.reads = Ghost(self.reads@ + 1); }
                if is_star_slash(b, j) {
                    n += 1;
                }
                j += 1;
            }
        }
        self.from = at;
        self.count = n;
        self.taken = true;
        n
    }
}

/// Whether a `*/` stands at `i`.
#[verus_spec(r => ensures r == star_slash(b@, i as int))]
fn is_star_slash(b: &[u8], i: usize) -> bool {
    i < b.len() && b.len() - i >= 2 && b[i] == b'*' && b[i + 1] == b'/'
}

/// Whether a `/*` stands at `i`.
#[verus_spec(r => ensures r == slash_star(b@, i as int))]
fn is_slash_star(b: &[u8], i: usize) -> bool {
    i < b.len() && b.len() - i >= 2 && b[i] == b'/' && b[i + 1] == b'*'
}

/// Where Elasticsearch's lexer ends the block comment that opens (`/*`) at
/// `start` of `b`; `None` when no `*/` follows, so it opens no comment.
///
/// With one `closes` for a source, asked at increasing starts as a lexer
/// does, what the calls read is linear: each comment's own bytes, and the
/// source once for the count. At an earlier start the count is taken again.
#[verus_spec(r =>
    requires
        start + 2 <= b@.len(),
        old(closes).wf(b@),
    ensures
        final(closes).wf(b@),
        final(closes).at() == start + 2,
        end_of(r) == comment_end(b@, start as int),
        match r {
            Some(e) => start + 4 <= e <= b@.len() && star_slash(b@, e - 2),
            None => forall|j: int| start + 2 <= j ==> !#[trigger] star_slash(b@, j),
        },
        old(closes).at() <= start + 2 ==> paid(
            3,
            old(closes).work(b@.len() as int),
            final(closes).work(b@.len() as int),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int,
            },
        ),
)]
pub fn nested_comment_end(b: &[u8], start: usize, closes: &mut Closes) -> Option<usize> {
    let len = b.len();
    let from = start + 2;
    let mut left = closes.count_from(b, from);
    proof! {
        lemma_comment_end(b@, start as int);
        lemma_closes_when_enough_follow(b@, from as int, 1);
    }
    if left == 0 {
        proof! { lemma_none_left(b@, from as int); }
        return None;
    }
    proof_decl! { let ghost counted = *closes; }
    // Every reading that is left starts at `i`, `depth` deep, and `left`
    // `*/` follow: enough to close.
    let mut depth: usize = 1;
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from == start + 2,
            from <= i <= len,
            1 <= depth <= left,
            depth <= i,
            left == stars_left(b@, i as int),
            comment_end(b@, start as int) == reading_end(b@, i as int, (depth as int, 0u8)),
            closes.wf(b@),
            closes.at() == from,
            old(closes).at() <= from ==> paid(
                0,
                old(closes).work(len as int),
                counted.work(len as int),
                0,
                0,
            ),
            closes.work(len as int).front == counted.work(len as int).front,
            counted.work(len as int).reads <= closes.work(len as int).reads
                <= counted.work(len as int).reads + 3 * (i - from),
        decreases len - i,
    ))]
    while i < len {
        proof! {
            closes.reads = Ghost(closes.reads@ + 3);
            reveal_with_fuel(reading_end, 2);
            reveal_with_fuel(stars_left, 3);
        }
        if is_star_slash(b, i) {
            if depth == 1 {
                return Some(i + 2);
            }
            proof! { lemma_closes_when_enough_follow(b@, i + 2, depth - 1); }
            depth -= 1;
            left -= 1;
            i += 2;
        } else if is_slash_star(b, i) {
            // The `*/` left once the opener has taken its `*`.
            let after = if is_star_slash(b, i + 1) {
                left - 1
            } else {
                left
            };
            proof! { lemma_closes_when_enough_follow(b@, i + 2, depth + 1); }
            if depth < after {
                depth += 1;
                left = after;
                i += 2;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    None
}

// The contract: what the code above is proved against. Ghost only, erased from
// a normal build.
verus! {

impl Closes {
    /// The offset counted from: 0 until a count is taken.
    pub closed spec fn at(self) -> int {
        if self.taken {
            self.from as int
        } else {
            0
        }
    }

    /// What it says of the source `b` is true.
    pub closed spec fn wf(self, b: Seq<u8>) -> bool {
        &&& 0 <= self.reads@
        &&& self.taken ==> self.from <= b.len() && self.count == stars_left(b, self.from as int)
    }

    /// The bytes it has read of a source of `n` bytes, and the front they
    /// moved (`opentide_spec::paid`): the count reads the source from where
    /// it is first taken, then up to where it is moved.
    pub closed spec fn work(self, n: int) -> Work {
        Work {
            reads: self.reads@,
            front: if self.taken {
                n + self.from
            } else {
                0
            },
        }
    }

    /// The front is within twice the source.
    pub proof fn lemma_front(self, b: Seq<u8>)
        requires
            self.wf(b),
        ensures
            0 <= self.work(b.len() as int).front <= 2 * b.len(),
            0 <= self.work(b.len() as int).reads,
    {
    }
}

/// Whether `b` has a `*/` at `i`.
pub open spec fn star_slash(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 1 < b.len() && b[i] == 42u8 && b[i + 1] == 47u8
}

/// Whether `b` has a `/*` at `i`.
pub open spec fn slash_star(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 1 < b.len() && b[i] == 47u8 && b[i + 1] == 42u8
}

/// The `*/` that start at or after `i`.
pub open spec fn stars_left(b: Seq<u8>, i: int) -> nat
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        0
    } else {
        ((if star_slash(b, i) {
            1int
        } else {
            0int
        }) + stars_left(b, i + 1)) as nat
    }
}

/// An end the scan returns, as `comment_end` gives it.
pub open spec fn end_of(end: Option<usize>) -> Option<int> {
    match end {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// `a`, or `b` where `a` has no end.
spec fn or_else(a: Option<int>, b: Option<int>) -> Option<int> {
    if a is Some {
        a
    } else {
        b
    }
}

/// Where the reading `r`, from byte `pos`, closes the outermost comment: the
/// first of its ways on, in the order of preference, that does.
spec fn reading_end(b: Seq<u8>, pos: int, r: CommentReading) -> Option<int>
    decreases b.len() - pos,
{
    if pos < 0 || pos >= b.len() {
        None
    } else if r.1 == 0u8 {
        let half = if b[pos] == 42u8 {
            reading_end(b, pos + 1, (r.0, 1u8))
        } else if b[pos] == 47u8 {
            reading_end(b, pos + 1, (r.0, 2u8))
        } else {
            None
        };
        or_else(half, reading_end(b, pos + 1, (r.0, 0u8)))
    } else if r.1 == 1u8 && b[pos] == 47u8 {
        if r.0 == 1 {
            Some(pos + 1)
        } else {
            reading_end(b, pos + 1, (r.0 - 1, 0u8))
        }
    } else if r.1 == 2u8 && b[pos] == 42u8 {
        reading_end(b, pos + 1, (r.0 + 1, 0u8))
    } else {
        None
    }
}

/// Where the first of `rs`, in order of preference, that closes does.
spec fn readings_end(b: Seq<u8>, pos: int, rs: Seq<CommentReading>) -> Option<int>
    decreases rs.len(),
{
    if rs.len() == 0 {
        None
    } else {
        or_else(reading_end(b, pos, rs[0]), readings_end(b, pos, rs.skip(1)))
    }
}

proof fn lemma_readings_push(b: Seq<u8>, pos: int, rs: Seq<CommentReading>, r: CommentReading)
    ensures
        readings_end(b, pos, rs.push(r)) == or_else(
            readings_end(b, pos, rs),
            reading_end(b, pos, r),
        ),
    decreases rs.len(),
{
    reveal_with_fuel(readings_end, 2);
    if rs.len() == 0 {
        assert(rs.push(r).skip(1) =~= Seq::<CommentReading>::empty());
    } else {
        assert(rs.push(r).skip(1) =~= rs.skip(1).push(r));
        lemma_readings_push(b, pos, rs.skip(1), r);
    }
}

proof fn lemma_readings_hold(b: Seq<u8>, pos: int, rs: Seq<CommentReading>, k: int)
    requires
        0 <= k < rs.len(),
        reading_end(b, pos, rs[k]) is Some,
    ensures
        readings_end(b, pos, rs) is Some,
    decreases k,
{
    if k > 0 {
        assert(rs.skip(1)[k - 1] == rs[k]);
        lemma_readings_hold(b, pos, rs.skip(1), k - 1);
    }
}

/// A reading a better one holds already ends where it does: dropping the
/// second changes nothing.
proof fn lemma_readings_dedup(b: Seq<u8>, pos: int, rs: Seq<CommentReading>, r: CommentReading)
    ensures
        readings_end(b, pos, push_reading(rs, r)) == or_else(
            readings_end(b, pos, rs),
            reading_end(b, pos, r),
        ),
{
    if rs.contains(r) {
        if reading_end(b, pos, r) is Some {
            let k = choose|k: int| 0 <= k < rs.len() && rs[k] == r;
            lemma_readings_hold(b, pos, rs, k);
        }
    } else {
        lemma_readings_push(b, pos, rs, r);
    }
}

/// One byte of the readings: where they end is where the ones after it end,
/// or here, if one closed.
proof fn lemma_step(
    b: Seq<u8>,
    pos: int,
    rs: Seq<CommentReading>,
    k: int,
    next: Seq<CommentReading>,
)
    requires
        0 <= pos < b.len(),
        0 <= k <= rs.len(),
    ensures
        ({
            let (stepped, closed) = comment_step(rs, b[pos], k, next);
            or_else(
                readings_end(b, pos + 1, stepped),
                if closed {
                    Some(pos + 1)
                } else {
                    None
                },
            ) == or_else(readings_end(b, pos + 1, next), readings_end(b, pos, rs.skip(k)))
        }),
    decreases rs.len() - k,
{
    reveal_with_fuel(comment_step, 1);
    if k >= rs.len() {
        assert(rs.skip(k).len() == 0);
    } else {
        let c = b[pos];
        let (depth, phase) = rs[k];
        assert(rs.skip(k)[0] == rs[k]);
        assert(rs.skip(k).skip(1) =~= rs.skip(k + 1));
        if phase == 0u8 {
            let half = if c == 42u8 {
                push_reading(next, (depth, 1u8))
            } else if c == 47u8 {
                push_reading(next, (depth, 2u8))
            } else {
                next
            };
            if c == 42u8 {
                lemma_readings_dedup(b, pos + 1, next, (depth, 1u8));
            } else if c == 47u8 {
                lemma_readings_dedup(b, pos + 1, next, (depth, 2u8));
            }
            lemma_readings_dedup(b, pos + 1, half, (depth, 0u8));
            lemma_step(b, pos, rs, k + 1, push_reading(half, (depth, 0u8)));
        } else if phase == 1u8 && c == 47u8 {
            if depth != 1 {
                lemma_readings_dedup(b, pos + 1, next, (depth - 1, 0u8));
                lemma_step(b, pos, rs, k + 1, push_reading(next, (depth - 1, 0u8)));
            }
        } else if phase == 2u8 && c == 42u8 {
            lemma_readings_dedup(b, pos + 1, next, (depth + 1, 0u8));
            lemma_step(b, pos, rs, k + 1, push_reading(next, (depth + 1, 0u8)));
        } else {
            lemma_step(b, pos, rs, k + 1, next);
        }
    }
}

proof fn lemma_readings_past(b: Seq<u8>, pos: int, rs: Seq<CommentReading>)
    requires
        pos >= b.len(),
    ensures
        readings_end(b, pos, rs) is None,
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_readings_past(b, pos, rs.skip(1));
    }
}

/// `comment_run`, which keeps every reading, ends where the readings do.
proof fn lemma_run(b: Seq<u8>, pos: int, rs: Seq<CommentReading>, best: Option<int>)
    requires
        0 <= pos,
    ensures
        comment_run(b, pos, rs, best) == or_else(readings_end(b, pos, rs), best),
    decreases b.len() - pos,
{
    reveal_with_fuel(comment_run, 1);
    if pos >= b.len() {
        lemma_readings_past(b, pos, rs);
    } else if rs.len() > 0 {
        let (next, closed) = comment_step(rs, b[pos], 0, Seq::empty());
        lemma_step(b, pos, rs, 0, Seq::empty());
        assert(rs.skip(0) =~= rs);
        lemma_run(
            b,
            pos + 1,
            next,
            if closed {
                Some(pos + 1)
            } else {
                best
            },
        );
    }
}

/// `comment_end` is where the one reading that opens the comment ends.
proof fn lemma_comment_end(b: Seq<u8>, start: int)
    requires
        0 <= start,
    ensures
        comment_end(b, start) == reading_end(b, start + 2, (1int, 0u8)),
{
    let rs = seq![(1int, 0u8)];
    lemma_run(b, start + 2, rs, None);
    reveal_with_fuel(readings_end, 2);
    assert(rs.skip(1) =~= Seq::<CommentReading>::empty());
}

/// A plain reading `depth` deep closes exactly when `depth` `*/` follow.
proof fn lemma_closes_when_enough_follow(b: Seq<u8>, pos: int, depth: int)
    requires
        0 <= pos,
        1 <= depth,
    ensures
        reading_end(b, pos, (depth, 0u8)) is Some <==> stars_left(b, pos) >= depth,
    decreases b.len() - pos,
{
    reveal_with_fuel(reading_end, 2);
    reveal_with_fuel(stars_left, 3);
    if pos < b.len() {
        lemma_closes_when_enough_follow(b, pos + 1, depth);
        if pos + 1 < b.len() {
            if star_slash(b, pos) && depth > 1 {
                lemma_closes_when_enough_follow(b, pos + 2, depth - 1);
            }
            if slash_star(b, pos) {
                lemma_closes_when_enough_follow(b, pos + 2, depth + 1);
            }
        }
    }
}

/// With none left to count, there is none.
proof fn lemma_none_left(b: Seq<u8>, i: int)
    requires
        0 <= i,
        stars_left(b, i) == 0,
    ensures
        forall|j: int| i <= j ==> !#[trigger] star_slash(b, j),
    decreases b.len() - i,
{
    reveal_with_fuel(stars_left, 1);
    if i < b.len() {
        lemma_none_left(b, i + 1);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn end(text: &str) -> Option<usize> {
        nested_comment_end(text.as_bytes(), 0, &mut Closes::new())
    }

    /// Elasticsearch's rule read the plain way, every reading kept: what
    /// [`nested_comment_end`] is proved equal to.
    fn by_readings(text: &[u8]) -> Option<usize> {
        let mut readings: Vec<(usize, u8)> = vec![(1, 0)];
        let mut best = None;
        for (i, &c) in text.iter().enumerate().skip(2) {
            let mut next: Vec<(usize, u8)> = Vec::new();
            for &(depth, phase) in &readings {
                let mut push = |r| {
                    if !next.contains(&r) {
                        next.push(r);
                    }
                };
                match phase {
                    0 => {
                        if c == b'*' {
                            push((depth, 1));
                        } else if c == b'/' {
                            push((depth, 2));
                        }
                        push((depth, 0));
                    }
                    1 if c == b'/' && depth == 1 => {
                        best = Some(i + 1);
                        break;
                    }
                    1 if c == b'/' => push((depth - 1, 0)),
                    2 if c == b'*' => push((depth + 1, 0)),
                    _ => {}
                }
            }
            readings = next;
        }
        best
    }

    #[test]
    fn every_short_comment_ends_as_the_readings_say() {
        let mut texts = vec![String::from("/*")];
        for _ in 0..9 {
            let longer: Vec<String> = texts
                .iter()
                .flat_map(|t| ['/', '*', 'x'].map(|c| format!("{t}{c}")))
                .collect();
            for text in &longer {
                assert_eq!(end(text), by_readings(text.as_bytes()), "{text}");
            }
            texts = longer;
        }
    }

    #[test]
    fn any_depth_is_followed() {
        for n in [47, 48, 97, 100_000] {
            let text = format!("/* {}{}", "/* ".repeat(n), "*/ ".repeat(n + 1));
            assert_eq!(end(&text), Some(text.len() - 1), "{n}");
        }
        // One `*/` for all of them: every opener but the first is text.
        let text = format!("/* {}*/", "/* ".repeat(100_000));
        assert_eq!(end(&text), Some(text.len()));
    }

    #[test]
    fn a_count_taken_once_serves_every_comment() {
        let text = "/* a /* b */ /* c */ /* d";
        let mut closes = Closes::new();
        let ends: Vec<Option<usize>> = text
            .match_indices("/*")
            .map(|(at, _)| nested_comment_end(text.as_bytes(), at, &mut closes))
            .collect();
        assert_eq!(ends, [Some(20), Some(12), Some(20), None]);
    }
}
