//! Falco's patterns that no operator of the MIR reads, written as RE2: a glob
//! with a bracket or a `?`, a path prefix of `pmatch`, and a `regex` with POSIX
//! quantifiers.
//!
//! `fnmatch` runs in the C locale, so `?` and a bracket take one byte, and an
//! `é` is two of them.
//!
//! What is written is proved to be what `globbed` and `posix` say of a glob, of a
//! path and of a `regex`. Trusted is only what some hexadecimal digits say: the
//! meaning names what it answers, and a test below holds it.
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{Named, among};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::posix_named;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, split, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use super::fnmatch::{self, Member, Part};
#[cfg(verus_keep_ghost)]
use super::globbed;
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::number::letters;
#[cfg(verus_keep_ghost)]
use super::posix;
#[cfg(verus_keep_ghost)]
use crate::pattern::views;

/// The most `?` in a run. Each more doubles the pattern.
#[verus_verify]
const MAX_MARKS: usize = 6;

/// A text with every RE2 metacharacter escaped.
#[verus_spec(
    ensures
        final(into)@ == old(into)@ + globbed::escaped(text@),
)]
fn escaped(text: &str, into: &mut String) {
    let all = letters(text);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == text@,
            i <= all@.len(),
            into@ == old(into)@ + globbed::escaped(all@.take(i as int)),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        let c = all[i];
        if matches!(
            c,
            '\\' | '.' | '+' | '*' | '?' | '(' | ')' | '|' | '[' | ']' | '{' | '}' | '^' | '$'
        ) {
            into.push('\\');
        }
        into.push(c);
        proof! {
            assert(all@.take(i + 1).drop_last() =~= all@.take(i as int));
            assert(into@ =~= old(into)@ + globbed::escaped(all@.take(i + 1)));
        }
        i += 1;
    }
    proof! { assert(all@.take(all@.len() as int) =~= text@); }
}

/// What a `[` starts.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
enum Bracket {
    /// It does not end, so `[` is a character.
    Literal,
    /// One that is not rewritten: it has bytes of longer characters, or a range
    /// that goes down.
    Beyond,
    /// It does not end, and is not rewritten: it stops behind the `-` of a range,
    /// or has an element that is not read.
    Never,
    Set {
        negated: bool,
        /// The members, as RE2 has them.
        members: String,
        /// The place behind the `]`.
        end: usize,
        /// Whether a member is of one letter case.
        cased: bool,
        /// Whether a member has the `/`.
        slash: bool,
    },
}

/// The members of a bracket that were read.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each says one thing that was read"
)]
struct Listing {
    members: String,
    beyond: bool,
    /// Whether an element is not read.
    unsaid: bool,
    cased: bool,
    slash: bool,
}

/// A member of a class: what stands for it in RE2's.
#[verus_spec(
    ensures
        final(into)@ == old(into)@ + globbed::in_class(c),
)]
fn member(c: char, into: &mut String) {
    if matches!(c, '\\' | ']' | '^' | '-' | '[' | '&' | '~' | '|') {
        into.push('\\');
    }
    into.push(c);
    proof! { assert(into@ =~= old(into)@ + globbed::in_class(c)); }
}

#[verus_verify]
impl Listing {
    /// A character, or a range of them.
    #[verus_spec(
        with Ghost(done): Ghost<Seq<Member>>
        requires
            old(self).lists(done),
        ensures
            final(self).lists(done.push(fnmatch::range(low, high))),
    )]
    #[expect(clippy::manual_is_ascii_check, reason = "the prover reads the ranges")]
    fn range(&mut self, low: char, high: char) {
        if low <= high && high <= '\u{7f}' {
            member(low, &mut self.members);
            if low != high {
                self.members.push('-');
                member(high, &mut self.members);
            }
            let small = matches!(low, 'a'..='z') && matches!(high, 'a'..='z');
            let capital = matches!(low, 'A'..='Z') && matches!(high, 'A'..='Z');
            if !small && !capital && (low <= 'z' && 'a' <= high || low <= 'Z' && 'A' <= high) {
                self.cased = true;
            }
            if low <= '/' && '/' <= high {
                self.slash = true;
            }
        } else {
            self.beyond = true;
        }
        proof! {
            reveal_strlit("-");
            let one = fnmatch::range(low, high);
            lemma_listed(done, one);
            assert(self.members@ =~= old(self).members@ + globbed::member_text(one));
        }
    }

    /// An element that is not read.
    #[verus_spec(
        with Ghost(done): Ghost<Seq<Member>>
        requires
            old(self).lists(done),
        ensures
            final(self).lists(done.push(Member::Unsaid)),
    )]
    fn unsaid(&mut self) {
        self.beyond = true;
        self.unsaid = true;
        proof! {
            lemma_listed(done, Member::Unsaid);
            assert(self.members@ =~= old(self).members@ + globbed::member_text(Member::Unsaid));
        }
    }

    /// The class of the name between two places.
    #[verus_spec(
        with Ghost(done): Ghost<Seq<Member>>
        requires
            old(self).lists(done),
            from <= to <= all@.len(),
        ensures
            final(self).lists(done.push(fnmatch::class_named(all@.subrange(from as int, to as int)))),
    )]
    fn class(&mut self, all: &[char], from: usize, to: usize) {
        proof_decl! { let ghost name = all@.subrange(from as int, to as int); }
        // The text, whether it is of one case, and whether it has the `/`.
        let found = if is_word(all, from, to, "alpha") {
            Some(("A-Za-z", false, false))
        } else if is_word(all, from, to, "digit") {
            Some(("0-9", false, false))
        } else if is_word(all, from, to, "alnum") {
            Some(("0-9A-Za-z", false, false))
        } else if is_word(all, from, to, "upper") {
            Some(("A-Z", true, false))
        } else if is_word(all, from, to, "lower") {
            Some(("a-z", true, false))
        } else if is_word(all, from, to, "space") {
            Some(("\\x09-\\x0d ", false, false))
        } else if is_word(all, from, to, "blank") {
            Some(("\\x09 ", false, false))
        } else if is_word(all, from, to, "punct") {
            Some(("\\x21-\\x2f\\x3a-\\x40\\x5b-\\x60\\x7b-\\x7e", false, true))
        } else if is_word(all, from, to, "xdigit") {
            Some(("0-9A-Fa-f", false, false))
        } else if is_word(all, from, to, "cntrl") {
            Some(("\\x00-\\x1f\\x7f", false, false))
        } else if is_word(all, from, to, "graph") {
            Some(("\\x21-\\x7e", false, true))
        } else if is_word(all, from, to, "print") {
            Some(("\\x20-\\x7e", false, true))
        } else {
            None
        };
        proof! {
            reveal(among);
            reveal_strlit("word");
            reveal_strlit("alpha");
            reveal_strlit("digit");
            reveal_strlit("alnum");
            reveal_strlit("upper");
            reveal_strlit("lower");
            reveal_strlit("space");
            reveal_strlit("blank");
            reveal_strlit("punct");
            reveal_strlit("xdigit");
            reveal_strlit("cntrl");
            reveal_strlit("graph");
            reveal_strlit("print");
            assert("word"@[0] == 'w');
        }
        match found {
            Some((text, cased, slash)) => {
                self.members.append(text);
                self.cased = self.cased || cased;
                self.slash = self.slash || slash;
            }
            None => {
                self.beyond = true;
                self.unsaid = true;
            }
        }
        proof! {
            let one = fnmatch::class_named(name);
            lemma_listed(done, one);
            assert(self.members@ =~= old(self).members@ + globbed::member_text(one));
        }
    }
}

/// Whether the characters between two places are those of a word.
#[verus_spec(r =>
    requires
        from <= to <= all@.len(),
    ensures
        r == (all@.subrange(from as int, to as int) == word@),
)]
fn is_word(all: &[char], from: usize, to: usize, word: &str) -> bool {
    let spelt = letters(word);
    if to - from != spelt.len() {
        proof! { assert(all@.subrange(from as int, to as int).len() != spelt@.len()); }
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= all@.len(),
            to - from == spelt@.len(),
            spelt@ == word@,
            i <= spelt@.len(),
            forall|k: int| 0 <= k < i ==> all@[from + k] == #[trigger] spelt@[k],
        decreases spelt@.len() - i
    ))]
    while i < spelt.len() {
        if all[from + i] != spelt[i] {
            proof! { assert(all@.subrange(from as int, to as int)[i as int] != spelt@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(all@.subrange(from as int, to as int) =~= spelt@); }
    true
}

/// Where the first `:]` from a place on is.
#[verus_spec(r =>
    requires
        from <= all@.len(),
    ensures
        match fnmatch::class_end(all@.skip(from as int)) {
            Some(n) => r matches Some(at) && at == from + n && at + 2 <= all@.len(),
            None => r is None,
        },
)]
fn class_end(all: &[char], from: usize) -> Option<usize> {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= all@.len(),
            fnmatch::class_end(all@.skip(from as int)) == match fnmatch::class_end(all@.skip(at as int)) {
                Some(n) => Some((n + (at - from)) as nat),
                None => None,
            },
        decreases all@.len() - at
    ))]
    while all.len() - at >= 2 {
        proof! {
            assert(all@.skip(at as int)[0] == all@[at as int]);
            assert(all@.skip(at as int)[1] == all@[at + 1]);
        }
        if all[at] == ':' && all[at + 1] == ']' {
            return Some(at);
        }
        proof! { assert(all@.skip(at as int).skip(1) =~= all@.skip(at + 1)); }
        at += 1;
    }
    None
}

/// The `[...]` of `fnmatch` that starts at a place.
#[verus_spec(r =>
    requires
        from < all@.len(),
    ensures
        brackets(all@, from as int, r),
)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(60), verifier::spinoff_prover)]
#[expect(clippy::too_many_lines, reason = "much of it is the proof")]
fn bracket(all: &[char], from: usize) -> Bracket {
    let mut at = from + 1;
    let negated = at < all.len() && (all[at] == '!' || all[at] == '^');
    if negated {
        at += 1;
    }
    let mut listing = Listing {
        members: String::new(),
        beyond: false,
        cased: false,
        slash: false,
        unsaid: false,
    };
    let mut first = true;
    proof_decl! {
        let ghost mut done = Seq::<Member>::empty();
        let ghost inside = all@.skip(at as int);
        let ghost start = at;
    }
    proof! {
        if from + 1 < all@.len() {
            assert(all@.skip(from as int)[1] == all@[from + 1]);
        }
        assert(inside =~= all@.skip(from as int).skip(if negated { 2int } else { 1int }));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from < start <= at <= all@.len(),
            negated == negates(all@.skip(from as int)),
            inside == all@.skip(from as int).skip(if negated { 2int } else { 1int }),
            listing.lists(done),
            fnmatch::members(inside, true) == prepended(done, fnmatch::members(all@.skip(at as int), first)),
        ensures
            listing.lists(done),
            fnmatch::members(inside, true) == prepended(done, fnmatch::Bracket::Open),
            negated == negates(all@.skip(from as int)),
            inside == all@.skip(from as int).skip(if negated { 2int } else { 1int }),
        decreases all@.len() - at
    ))]
    while at < all.len() {
        proof_decl! { let ghost p = all@.skip(at as int); }
        proof! {
            assert(p[0] == all@[at as int]);
            if at + 1 < all@.len() {
                assert(p[1] == all@[at + 1]);
                assert(p.skip(2) =~= all@.skip(at + 2));
            }
            assert(p.skip(1) =~= all@.skip(at + 1));
        }
        let c = all[at];
        if c == ']' && !first {
            proof! {
                lemma_prepended(done, fnmatch::Bracket::Ends(Seq::empty(), p.skip(1)));
                assert(done + Seq::<Member>::empty() =~= done);
                assert(fnmatch::members(p, first) == fnmatch::Bracket::Ends(Seq::empty(), p.skip(1)));
                assert(fnmatch::members(inside, true) == fnmatch::Bracket::Ends(done, all@.skip(at + 1)));
                assert(all@.skip(at + 1).len() < all@.skip(from as int).len());
                assert(negates(all@.skip(from as int)) == negated);
            }
            return if listing.beyond {
                Bracket::Beyond
            } else {
                Bracket::Set {
                    negated,
                    members: listing.members,
                    end: at + 1,
                    cased: listing.cased,
                    slash: listing.slash,
                }
            };
        }
        first = false;
        let more = all.len() - at > 1;
        let named = if c == '[' && more && all[at + 1] == ':' {
            class_end(all, at + 2)
        } else {
            None
        };
        if let Some(end) = named {
            proof! {
                assert(p.subrange(2, end - at) =~= all@.subrange(at + 2, end as int));
                assert(p.skip(end - at + 2) =~= all@.skip(end + 2));
                let one = fnmatch::class_named(all@.subrange(at + 2, end as int));
                lemma_and(done, one, fnmatch::members(all@.skip(end + 2), false));
            }
            proof_with! { Ghost(done) }
            listing.class(all, at + 2, end);
            proof! { done = done.push(fnmatch::class_named(all@.subrange(at + 2, end as int))); }
            at = end + 2;
            continue;
        }
        if c == '[' && more && matches!(all[at + 1], ':' | '.' | '=') {
            proof! { lemma_and(done, Member::Unsaid, fnmatch::members(all@.skip(at + 1), false)); }
            proof_with! { Ghost(done) }
            listing.unsaid();
            proof! { done = done.push(Member::Unsaid); }
            at += 1;
            continue;
        }
        let low = if c == '\\' {
            if !more {
                proof! {
                    assert(fnmatch::members(p, first) is Open);
                    lemma_prepended(done, fnmatch::Bracket::Open);
                }
                return unterminated(&listing);
            }
            at += 2;
            all[at - 1]
        } else {
            at += 1;
            c
        };
        // What is read behind it, as a range may start there.
        proof_decl! { let ghost q = all@.skip(at as int); }
        proof! {
            assert(fnmatch::members(inside, true) == prepended(done, fnmatch::ranged(low, q))) by {
                if c == '\\' {
                    assert(p.skip(2) =~= q);
                }
            }
            if at < all@.len() {
                assert(q[0] == all@[at as int]);
            }
            if at + 1 < all@.len() {
                assert(q[1] == all@[at + 1]);
                assert(q.skip(2) =~= all@.skip(at + 2));
            }
            if at + 2 < all@.len() {
                assert(q[2] == all@[at + 2]);
                assert(q.skip(3) =~= all@.skip(at + 3));
            }
        }
        // The text stops behind the `-` of a range.
        if all.len() - at == 1 && all[at] == '-' {
            proof! {
                let never = fnmatch::Bracket::Never(Seq::empty());
                lemma_and(done, fnmatch::range(low, low), never);
                lemma_prepended(done.push(fnmatch::range(low, low)), never);
            }
            return Bracket::Never;
        }
        // A `-` before the end is a character.
        if all.len() - at < 2 || all[at] != '-' || all[at + 1] == ']' {
            proof! { lemma_and(done, fnmatch::range(low, low), fnmatch::members(q, false)); }
            proof_with! { Ghost(done) }
            listing.range(low, low);
            proof! { done = done.push(fnmatch::range(low, low)); }
        } else if all[at + 1] == '\\' {
            if all.len() - at < 3 {
                proof! { lemma_prepended(done, fnmatch::Bracket::Open); }
                return unterminated(&listing);
            }
            let high = all[at + 2];
            proof! { lemma_and(done, fnmatch::range(low, high), fnmatch::members(q.skip(3), false)); }
            proof_with! { Ghost(done) }
            listing.range(low, high);
            proof! { done = done.push(fnmatch::range(low, high)); }
            at += 3;
        } else if all[at + 1] == '[' {
            // An element of a collation, such as `[.a.]`.
            proof! { lemma_and(done, Member::Unsaid, fnmatch::members(q.skip(2), false)); }
            proof_with! { Ghost(done) }
            listing.unsaid();
            proof! { done = done.push(Member::Unsaid); }
            at += 2;
        } else {
            let high = all[at + 1];
            proof! { lemma_and(done, fnmatch::range(low, high), fnmatch::members(q.skip(2), false)); }
            proof_with! { Ghost(done) }
            listing.range(low, high);
            proof! { done = done.push(fnmatch::range(low, high)); }
            at += 2;
        }
    }
    proof! { lemma_prepended(done, fnmatch::Bracket::Open); }
    unterminated(&listing)
}

/// What a `[` starts where its bracket does not end.
#[verus_spec(r =>
    ensures
        r == (if listing.unsaid {
            Bracket::Never
        } else {
            Bracket::Literal
        }),
)]
fn unterminated(listing: &Listing) -> Bracket {
    if listing.unsaid {
        Bracket::Never
    } else {
        Bracket::Literal
    }
}

/// A part of a glob.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
enum Piece {
    Text(String),
    /// One of some characters of one byte.
    Of(String),
    /// A run of wildcards.
    Wild(Run),
}

/// Wildcards that stand together.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
struct Run {
    /// A `*`, which is any number of bytes more, before the brackets.
    before: bool,
    /// And after them.
    after: bool,
    /// How many bytes at the least.
    marks: usize,
    /// The members of the negated brackets among them, which take one byte each
    /// too.
    but: Vec<String>,
}

/// The run at the end of some pieces, taken off them, or a new one.
#[verus_spec(r =>
    ensures
        (seen(final(pieces)@), run_in(r)) == globbed::run_of(seen(old(pieces)@)),
        final(pieces)@.len() <= old(pieces)@.len(),
        forall|k: int| 0 <= k < final(pieces)@.len() ==> #[trigger] final(pieces)@[k] == old(pieces)@[k],
        r.marks == 0 || (old(pieces)@.len() > 0 && old(pieces)@.last() == Piece::Wild(r)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "the proof takes them apart")
)]
fn run(pieces: &mut Vec<Piece>) -> Run {
    proof! { lemma_seen(pieces@); }
    if !pieces.is_empty() && matches!(pieces[pieces.len() - 1], Piece::Wild(_)) {
        if let Some(Piece::Wild(run)) = pieces.pop() {
            proof! { assert(seen(pieces@) =~= seen(old(pieces)@).drop_last()); }
            return run;
        }
    }
    let run = Run {
        before: false,
        after: false,
        marks: 0,
        but: Vec::new(),
    };
    proof! { assert(views(run.but@) =~= Seq::<Text>::empty()); }
    run
}

/// A piece at the end of some.
#[verus_spec(
    ensures
        final(pieces)@ == old(pieces)@.push(piece),
        seen(final(pieces)@) == seen(old(pieces)@).push(piece_in(piece)),
)]
fn push(pieces: &mut Vec<Piece>, piece: Piece) {
    pieces.push(piece);
    proof! { assert(seen(pieces@) =~= seen(old(pieces)@).push(piece_in(piece))); }
}

/// A character behind the pieces.
#[verus_spec(
    with Ghost(most): Ghost<usize>
    requires
        forall|k: int| 0 <= k < old(pieces)@.len() ==> marks_within(#[trigger] old(pieces)@[k], most as nat),
    ensures
        seen(final(pieces)@) == globbed::with_char(seen(old(pieces)@), c),
        forall|k: int| 0 <= k < final(pieces)@.len() ==> marks_within(#[trigger] final(pieces)@[k], most as nat),
    )]
fn character(pieces: &mut Vec<Piece>, c: char) {
    proof! { lemma_seen(pieces@); }
    if !pieces.is_empty() && matches!(pieces[pieces.len() - 1], Piece::Text(_)) {
        if let Some(Piece::Text(mut before)) = pieces.pop() {
            proof! { assert(seen(pieces@) =~= seen(old(pieces)@).drop_last()); }
            before.push(c);
            push(pieces, Piece::Text(before));
        }
    } else {
        let mut text = String::new();
        text.push(c);
        proof! { assert(text@ =~= seq![c]); }
        push(pieces, Piece::Text(text));
    }
}

/// The parts of a glob; `None` for one that is not rewritten: with `folds` also
/// for one that RE2 reads another way in either case, and in a `path` for a
/// bracket that has the `/`.
#[verus_spec(r =>
    ensures
        match globbed::gather(pattern@, folds, path) {
            Some(of) => r matches Some(it) && seen(it@) == of,
            None => r is None,
        },
)]
#[expect(clippy::too_many_lines, reason = "much of it is the proof")]
fn pieces(pattern: &str, folds: bool, path: bool) -> Option<Vec<Piece>> {
    let all = letters(pattern);
    let mut made: Vec<Piece> = Vec::new();
    let mut i = 0;
    proof! {
        assert(all@.skip(0) =~= all@);
        assert(seen(made@) =~= Seq::<globbed::Piece>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == pattern@,
            i <= all@.len(),
            globbed::gather(pattern@, folds, path) == globbed::gathered_from(seen(made@), all@.skip(i as int), folds, path),
            forall|k: int| 0 <= k < made@.len() ==> marks_within(#[trigger] made@[k], i as nat),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! {
            let ghost p = all@.skip(i as int);
            let ghost done = seen(made@);
        }
        proof! {
            assert(p[0] == all@[i as int]);
            if i + 1 < all@.len() {
                assert(p[1] == all@[i + 1]);
                assert(p.skip(2) =~= all@.skip(i + 2));
            }
            assert(p.skip(1) =~= all@.skip(i + 1));
        }
        match all[i] {
            '*' => {
                let mut wild = run(&mut made);
                if wild.but.is_empty() {
                    wild.before = true;
                } else {
                    wild.after = true;
                }
                push(&mut made, Piece::Wild(wild));
                proof! { lemma_step(done, p, Part::Run, 1, folds, path); }
                i += 1;
            }
            '?' => {
                let mut wild = run(&mut made);
                wild.marks += 1;
                push(&mut made, Piece::Wild(wild));
                proof! { lemma_step(done, p, Part::One, 1, folds, path); }
                i += 1;
            }
            // With one at the very end `fnmatch` matches nothing.
            '\\' => {
                if all.len() - i < 2 {
                    return None;
                }
                proof_with! { Ghost(i) }
                character(&mut made, all[i + 1]);
                proof! { lemma_step(done, p, Part::Is(p[1]), 2, folds, path); }
                i += 2;
            }
            '[' => {
                let found = bracket(&all, i);
                proof_decl! { let ghost r = found; }
                proof! { assert(brackets(all@, i as int, r)); }
                match found {
                    Bracket::Literal => {
                        proof! { lemma_step(done, p, Part::Is('['), 1, folds, path); }
                        proof_with! { Ghost(i) }
                        character(&mut made, '[');
                        i += 1;
                    }
                    Bracket::Beyond => {
                        proof! { lemma_beyond(done, all@, i as int, folds, path); }
                        return None;
                    }
                    Bracket::Never => {
                        proof! { lemma_never(done, all@, i as int, folds, path); }
                        return None;
                    }
                    Bracket::Set {
                        negated,
                        members,
                        end,
                        cased,
                        slash,
                    } => {
                        proof! { lemma_set(done, all@, i as int, negated, members@, end as int, cased, slash, folds, path); }
                        if (folds && cased) || (path && !negated && slash) {
                            return None;
                        }
                        if negated {
                            let mut wild = run(&mut made);
                            proof_decl! { let ghost before = views(wild.but@); }
                            proof! { assert(views(wild.but@.push(members)) =~= before.push(members@)); }
                            wild.but.push(members);
                            push(&mut made, Piece::Wild(wild));
                        } else {
                            push(&mut made, Piece::Of(members));
                        }
                        i = end;
                    }
                }
            }
            c => {
                proof_with! { Ghost(i) }
                character(&mut made, c);
                proof! { lemma_step(done, p, Part::Is(c), 1, folds, path); }
                i += 1;
            }
        }
    }
    proof! {
        assert(all@.skip(i as int) =~= Seq::<char>::empty());
        assert(fnmatch::parts(all@.skip(i as int)) == Some(Seq::<Part>::empty()));
    }
    Some(made)
}

/// The characters of `size` bytes.
#[verus_spec(r =>
    ensures
        r@ == globbed::of_size(size as nat, path),
)]
fn of_size(size: usize, path: bool) -> &'static str {
    if size == 1 {
        if path {
            "[\\x00-.0-\\x7f]"
        } else {
            "[\\x00-\\x7f]"
        }
    } else if size == 2 {
        "[\u{80}-\u{7ff}]"
    } else if size == 3 {
        "[\u{800}-\u{ffff}]"
    } else {
        "[\u{10000}-\u{10ffff}]"
    }
}

/// Any number of bytes.
#[verus_spec(r =>
    ensures
        r@ == globbed::any(path),
)]
fn any(path: bool) -> &'static str {
    if path { "[^/]*" } else { ".*" }
}

/// `count` bytes, and with `more` any number after them, as whole characters.
#[verus_spec(
    ensures
        final(into)@ == old(into)@ + globbed::bytes(count as nat, more, path),
    decreases count,
)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(100), verifier::spinoff_prover)]
fn bytes(count: usize, more: bool, path: bool, into: &mut String) {
    if count == 0 {
        if more {
            into.append(any(path));
        }
    } else if count == 1 {
        into.append(if !more {
            of_size(1, path)
        } else if path {
            "[^/]+"
        } else {
            ".+"
        });
    } else {
        into.append("(?:");
        let mut size = 1;
        // A longer character is as good where more may follow.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= size <= 5,
                count >= 2,
            invariant_except_break
                into@ + globbed::choices(size as nat, count as nat, more, path)
                    == old(into)@ + "(?:"@ + globbed::choices(1, count as nat, more, path),
            ensures
                into@ == old(into)@ + "(?:"@ + globbed::choices(1, count as nat, more, path),
            decreases 5 - size
        ))]
        while size <= 4 {
            if size > count && !more {
                proof! { assert(into@ + Seq::<char>::empty() =~= into@); }
                break;
            }
            proof_decl! {
                let ghost before = into@;
                let ghost next = globbed::choices(size as nat + 1, count as nat, more, path);
            }
            if size > 1 {
                into.append("|");
            }
            into.append(of_size(size, path));
            bytes(count.saturating_sub(size), more, path, into);
            proof! {
                reveal_strlit("|");
                assert(into@ + next =~= before + globbed::choices(size as nat, count as nat, more, path));
            }
            size += 1;
            proof! {
                if size == 5 {
                    assert(into@ + Seq::<char>::empty() =~= into@);
                }
            }
        }
        into.append(")");
        proof! { assert(into@ =~= old(into)@ + globbed::bytes(count as nat, more, path)); }
    }
    proof! { assert(into@ =~= old(into)@ + globbed::bytes(count as nat, more, path)); }
}

/// A run of wildcards; `None` for one that is not written.
#[verus_spec(r =>
    ensures
        match globbed::run_text(run_in(*run), path) {
            Some(of) => r is Some && final(into)@ == old(into)@ + of,
            None => r is None,
        },
)]
fn wildcards(run: &Run, path: bool, into: &mut String) -> Option<()> {
    if run.but.is_empty() && run.marks <= MAX_MARKS {
        bytes(run.marks, run.before, path, into);
    } else if run.but.len() == 1 && run.marks == 0 {
        proof! { assert(views(run.but@)[0] == run.but@[0]@); }
        if run.before {
            into.append(any(path));
        }
        into.append("[^");
        into.append(&run.but[0]);
        if path {
            into.append("/");
        }
        // Next to a `*` it may take one byte of a longer character.
        if !(run.before || run.after) {
            into.append("\u{80}-\u{10ffff}");
        }
        into.append("]");
        if run.after {
            into.append(any(path));
        }
        proof! {
            let of = globbed::run_text(run_in(*run), path)->0;
            assert(into@ =~= old(into)@ + of);
        }
    } else {
        return None;
    }
    Some(())
}

/// A glob of `fnmatch` as a pattern for a whole text; in a `path`, its wildcards
/// stay within one component. `None` for one that is not rewritten.
#[verus_spec(r =>
    ensures
        match globbed::glob_text(pattern@, folds, path) {
            Some(of) => r is Some && final(into)@ == old(into)@ + of,
            None => r is None,
        },
)]
#[expect(clippy::question_mark, reason = "a proof stands before the return")]
fn glob(pattern: &str, folds: bool, path: bool, into: &mut String) -> Option<()> {
    let made = pieces(pattern, folds, path)?;
    proof_decl! { let ghost of = seen(made@); }
    proof! {
        lemma_seen(made@);
        assert(of.take(0) =~= Seq::<globbed::Piece>::empty());
        assert(into@ + Seq::<char>::empty() =~= into@);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= made@.len(),
            of == seen(made@),
            of.len() == made@.len(),
            globbed::gather(pattern@, folds, path) == Some(of),
            globbed::pieces_text(of.take(i as int), path) matches Some(t) && into@ == old(into)@ + t,
        decreases made@.len() - i
    ))]
    while i < made.len() {
        proof_decl! { let ghost before = into@; }
        proof! {
            lemma_seen(made@);
            assert(of.take(i + 1).drop_last() =~= of.take(i as int));
            assert(of.take(i + 1).last() == piece_in(made@[i as int]));
        }
        let written = match &made[i] {
            Piece::Text(text) => {
                escaped(text, into);
                Some(())
            }
            Piece::Of(members) => {
                into.append("[");
                into.append(members);
                into.append("]");
                Some(())
            }
            Piece::Wild(run) => wildcards(run, path, into),
        };
        if written.is_none() {
            proof! { lemma_unwritten(of, i + 1, path); }
            return None;
        }
        proof! {
            let last = globbed::piece_text(of[i as int], path)->0;
            assert(into@ =~= before + last);
            let t = globbed::pieces_text(of.take(i + 1), path)->0;
            assert(into@ =~= old(into)@ + t);
        }
        i += 1;
    }
    proof! { assert(of.take(i as int) =~= of); }
    Some(())
}

/// Whether the MIR reads a glob another way than `fnmatch` does: a bracket, a
/// `?` that is one character there, and a `\` at the very end. A `?` next to a
/// `*` is one or more of either.
#[verus_spec(r =>
    ensures
        r == meaning::beyond_glob(pattern@),
)]
pub(super) fn beyond_glob(pattern: &str) -> bool {
    let Some(made) = pieces(pattern, false, false) else {
        return true;
    };
    proof_decl! { let ghost of = seen(made@); }
    proof! { lemma_seen(made@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= made@.len(),
            of == seen(made@),
            of.len() == made@.len(),
            globbed::gather(pattern@, false, false) == Some(of),
            forall|k: int| 0 <= k < i ==> !globbed::is_beyond(#[trigger] of[k]),
        decreases made@.len() - i
    ))]
    while i < made.len() {
        proof! {
            lemma_seen(made@);
            assert(of[i as int] == piece_in(made@[i as int]));
        }
        let beyond = match &made[i] {
            Piece::Text(_) => false,
            Piece::Of(_) => true,
            Piece::Wild(run) => {
                !run.but.is_empty() || run.marks > 1 || (run.marks == 1 && !run.before)
            }
        };
        if beyond {
            proof! {
                assert(globbed::is_beyond(of[i as int]));
                assert(globbed::some_beyond(of));
                assert(globbed::gather(pattern@, false, false) == Some(of));
            }
            return true;
        }
        i += 1;
    }
    false
}

/// A glob as RE2, with the flag `s`: its wildcards take line breaks too; with
/// `folds` for `iglob`. `None` for one that is not rewritten.
#[verus_spec(r =>
    ensures
        match meaning::glob_regex(pattern@, folds) {
            Some(of) => r matches Some(it) && it@ == of,
            None => r is None,
        },
)]
pub(super) fn of_glob(pattern: &str, folds: bool) -> Option<String> {
    let mut made = String::new();
    glob(pattern, folds, false, &mut made)?;
    proof! {
        assert(Seq::<char>::empty() + meaning::glob_regex(pattern@, folds)->0 =~= made@);
    }
    Some(made)
}

/// The components of a path: what stands between its slashes, without the empty
/// ones.
#[verus_spec(r =>
    ensures
        views(r@) == fnmatch::components(path@),
)]
fn components(path: &str) -> Vec<String> {
    let all = letters(path);
    let mut made: Vec<String> = Vec::new();
    let mut now = String::new();
    let mut i = 0;
    proof! {
        assert(all@.skip(0) =~= all@);
        assert(views(made@) =~= Seq::<Text>::empty());
        lemma_split(Seq::empty(), all@);
        assert(Seq::<char>::empty() + all@ =~= all@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == path@,
            i <= all@.len(),
            fnmatch::components(path@) == views(made@) + cut(now@, all@.skip(i as int)),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! {
            let ghost p = all@.skip(i as int);
            let ghost before = views(made@);
            let ghost current = now@;
        }
        proof! {
            assert(p[0] == all@[i as int]);
            assert(p.skip(1) =~= all@.skip(i + 1));
        }
        if all[i] != '/' {
            now.push(all[i]);
        } else if !now.is_empty() {
            made.push(now);
            now = String::new();
            proof! {
                assert(views(made@) =~= before.push(current));
                assert(now@ =~= Seq::<char>::empty());
                assert(before + cut(current, p) =~= views(made@) + cut(now@, all@.skip(i + 1)));
            }
        }
        proof! {
            if current.len() == 0 {
                assert(current =~= Seq::<char>::empty());
            }
        }
        i += 1;
    }
    proof! { assert(all@.skip(i as int) =~= Seq::<char>::empty()); }
    if !now.is_empty() {
        proof_decl! { let ghost before = views(made@); let ghost current = now@; }
        made.push(now);
        proof! { assert(views(made@) =~= before + seq![current]); }
    }
    proof! { assert(views(made@) + Seq::<Text>::empty() =~= views(made@)); }
    made
}

/// Whether a component has a glob character.
#[verus_spec(r =>
    ensures
        r == fnmatch::is_globbed(of@),
)]
fn has_a_glob(of: &str) -> bool {
    let all = letters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> !(#[trigger] all@[k] == '*' || all@[k] == '?' || all@[k] == '['),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if matches!(all[i], '*' | '?' | '[') {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether every character of a component is a `*`.
#[verus_spec(r =>
    ensures
        r == globbed::all_stars(of@),
)]
fn is_stars(of: &str) -> bool {
    let all = letters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] all@[k] == '*',
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if all[i] != '*' {
            return false;
        }
        i += 1;
    }
    true
}

/// The paths under `prefix` as `pmatch` has them: its components are the first
/// of the path's, and empty ones do not count. `None` for a prefix that is not
/// rewritten.
#[verus_spec(r =>
    ensures
        match meaning::under_regex(prefix@) {
            Some(of) => r matches Some(it) && it@ == of,
            None => r is None,
        },
)]
#[expect(clippy::question_mark, reason = "a proof stands before the return")]
pub(super) fn under(prefix: &str) -> Option<String> {
    let all = components(prefix);
    proof_decl! { let ghost of = views(all@); }
    let mut made = String::new();
    made.append("/*");
    proof! {
        assert(of.take(0) =~= Seq::<Text>::empty());
        assert(made@ =~= "/*"@ + Seq::<char>::empty());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            of == views(all@),
            of == fnmatch::components(prefix@),
            globbed::components_text(of.take(i as int)) matches Some(t) && made@ == "/*"@ + t,
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = globbed::components_text(of.take(i as int))->0; }
        proof! {
            assert(of.take(i + 1).drop_last() =~= of.take(i as int));
            assert(of.take(i + 1).last() == all@[i as int]@);
            if i == 0 {
                assert(before =~= Seq::<char>::empty());
            }
        }
        if i > 0 {
            made.append("/+");
        }
        proof_decl! { let ghost slashed = made@; }
        let written = if is_stars(&all[i]) {
            // A component that is there has a byte.
            made.append("[^/]+");
            Some(())
        } else if has_a_glob(&all[i]) {
            glob(&all[i], false, true, &mut made)
        } else {
            escaped(&all[i], &mut made);
            Some(())
        };
        if written.is_none() {
            proof! { lemma_unwritten_component(of, i + 1); }
            return None;
        }
        proof! {
            let last = globbed::component_text(of[i as int])->0;
            assert(made@ =~= slashed + last);
            let t = globbed::components_text(of.take(i + 1))->0;
            assert(made@ =~= "/*"@ + t);
        }
        i += 1;
    }
    proof! { assert(of.take(i as int) =~= of); }
    made.append("(/.*)?");
    Some(made)
}

/// Where the first `c` from a place on is, or the length.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        from <= r <= of@.len(),
        r - from == posix::first_of(of@.skip(from as int), c),
)]
fn seek(of: &[char], from: usize, c: char) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            posix::first_of(of@.skip(from as int), c) == (i - from) + posix::first_of(
                of@.skip(i as int),
                c,
            ),
        decreases of@.len() - i
    ))]
    while i < of.len() && of[i] != c {
        proof! { assert(of@.skip(i as int).skip(1) =~= of@.skip(i + 1)); }
        i += 1;
    }
    i
}

/// Whether that is a count of a repetition.
#[verus_spec(r =>
    ensures
        r == posix::is_count(of@),
)]
fn count(of: &[char]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> posix::is_digit(#[trigger] of@[k]),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        if !of[i].is_ascii_digit() {
            return false;
        }
        i += 1;
    }
    !of.is_empty() && of.len() <= 9 && (of[0] != '0' || of.len() == 1)
}

/// The length of the quantifier at a place, 0 where there is none.
#[verus_spec(r =>
    requires
        at <= of@.len(),
    ensures
        r == posix::quantifier(of@.skip(at as int)),
        at + r <= of@.len(),
)]
fn quantifier(of: &[char], at: usize) -> usize {
    if at >= of.len() {
        return 0;
    }
    match of[at] {
        '*' | '+' | '?' => 1,
        '{' => {
            let end = seek(of, at + 1, '}');
            proof! { assert(of@.skip(at as int).skip(1) =~= of@.skip(at + 1)); }
            if end == of.len() {
                return 0;
            }
            let inside = slice_subrange(of, at + 1, end);
            proof! { assert(inside@ =~= of@.skip(at as int).subrange(1, end - at)); }
            let comma = seek(inside, 0, ',');
            proof! { assert(inside@.skip(0) =~= inside@); }
            let least = slice_subrange(inside, 0, comma);
            proof! { assert(least@ =~= inside@.take(comma as int)); }
            let mut bounds = count(least);
            if bounds && comma < inside.len() && comma + 1 < inside.len() {
                let most = slice_subrange(inside, comma + 1, inside.len());
                proof! { assert(most@ =~= inside@.skip(comma + 1)); }
                bounds = count(most);
            }
            if bounds { end - at + 1 } else { 0 }
        }
        _ => 0,
    }
}

#[verus_spec(r =>
    ensures
        r == posix::is_octal(c),
)]
fn octal(c: char) -> bool {
    matches!(c, '0'..='7')
}

/// Whether the POSIX mode takes a `\` before `c`.
#[verus_spec(r =>
    ensures
        r == posix::escapes(c, then_octal),
)]
fn escapes(c: char, then_octal: bool) -> bool {
    (matches!(c, '1'..='7') && then_octal)
        || !c.is_ascii_alphanumeric()
        || matches!(c, '0' | 'a' | 'f' | 'n' | 'r' | 't' | 'v' | 'x')
}

/// Where the hexadecimal digits from a place on end.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        from <= r <= of@.len(),
        r - from == posix::hex_digits(of@.skip(from as int)),
)]
fn hex_end(of: &[char], from: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            posix::hex_digits(of@.skip(from as int)) == (i - from) + posix::hex_digits(
                of@.skip(i as int),
            ),
        decreases of@.len() - i
    ))]
    while i < of.len() && of[i].is_ascii_hexdigit() {
        proof! { assert(of@.skip(i as int).skip(1) =~= of@.skip(i + 1)); }
        i += 1;
    }
    i
}

/// The length of the escape at a place, where a `\` stands.
#[verus_spec(r =>
    requires
        at < of@.len(),
        of@[at as int] == '\\',
    ensures
        match posix::escape_len(of@.skip(at as int)) {
            Some(n) => r == Some(n as usize) && 0 < n && at + n <= of@.len(),
            None => r is None,
        },
)]
fn escape(of: &[char], at: usize) -> Option<usize> {
    let left = of.len() - at;
    if left < 2 {
        return None;
    }
    let c = of[at + 1];
    if !escapes(c, left > 2 && octal(of[at + 2])) {
        return None;
    }
    if octal(c) {
        return Some(if left > 2 && octal(of[at + 2]) {
            if left > 3 && octal(of[at + 3]) { 4 } else { 3 }
        } else {
            2
        });
    }
    if c == 'x' && left > 2 && of[at + 2] == '{' {
        let end = hex_end(of, at + 3);
        proof! { assert(of@.skip(at as int).skip(3) =~= of@.skip(at + 3)); }
        return Some(if end > at + 3 && end < of.len() && of[end] == '}' {
            end - at + 1
        } else {
            2
        });
    }
    if c == 'x' && left > 3 && of[at + 2].is_ascii_hexdigit() && of[at + 3].is_ascii_hexdigit() {
        Some(4)
    } else {
        Some(2)
    }
}

/// Where the first `:]` from a place on is.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        match posix::name_end(of@.skip(from as int)) {
            Some(n) => r == Some((from + n) as usize) && from + n + 2 <= of@.len(),
            None => r is None,
        },
)]
fn name_end(of: &[char], from: usize) -> Option<usize> {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            posix::name_end(of@.skip(from as int)) == posix::longer(
                (i - from) as nat,
                posix::name_end(of@.skip(i as int)),
            ),
        decreases of@.len() - i
    ))]
    while of.len() - i >= 2 {
        if of[i] == ':' && of[i + 1] == ']' {
            return Some(i);
        }
        proof! { assert(of@.skip(i as int).skip(1) =~= of@.skip(i + 1)); }
        i += 1;
    }
    None
}

/// The length of the character of a class at a place: an escape or any other.
#[verus_spec(r =>
    requires
        at <= of@.len(),
    ensures
        match posix::char_len(of@.skip(at as int)) {
            Some(n) => r == Some(n as usize) && 0 < n && at + n <= of@.len(),
            None => r is None,
        },
)]
fn class_char(of: &[char], at: usize) -> Option<usize> {
    if at >= of.len() {
        None
    } else if of[at] == '\\' {
        escape(of, at)
    } else {
        Some(1)
    }
}

/// The length of the character or the range of a class at a place.
#[verus_spec(r =>
    requires
        at <= of@.len(),
    ensures
        match posix::range_len(of@.skip(at as int)) {
            Some(n) => r == Some(n as usize) && 0 < n && at + n <= of@.len(),
            None => r is None,
        },
)]
fn range(of: &[char], at: usize) -> Option<usize> {
    let low = class_char(of, at)?;
    proof! { assert(of@.len() == of.len()); }
    let next = at + low;
    if of.len() - next > 1 && of[next] == '-' && of[next + 1] != ']' {
        proof! { assert(of@.skip(at as int).skip(low + 1) =~= of@.skip(next + 1)); }
        let high = class_char(of, next + 1)?;
        Some(low + 1 + high)
    } else {
        Some(low)
    }
}

/// Where the class whose members start at a place ends, after its `]`.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        match posix::members_len(of@.skip(from as int), true) {
            Some(n) => r == Some((from + n) as usize) && 0 < n && from + n <= of@.len(),
            None => r is None,
        },
)]
fn posix_class_end(of: &[char], from: usize) -> Option<usize> {
    let mut i = from;
    let mut first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= of@.len(),
            first ==> i == from,
            posix::members_len(of@.skip(from as int), true) == posix::longer(
                (i - from) as nat,
                posix::members_len(of@.skip(i as int), first),
            ),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        proof_decl! { let ghost p = of@.skip(i as int); }
        let c = of[i];
        if c == ']' && !first {
            return Some(i + 1);
        }
        if c == '-' && !first && !(of.len() - i > 1 && of[i + 1] == ']') {
            return None;
        }
        let mut named = None;
        if c == '[' && of.len() - i > 1 && of[i + 1] == ':' {
            proof! { assert(p.skip(2) =~= of@.skip(i + 2)); }
            named = name_end(of, i + 2);
        }
        let next = match named {
            Some(end) => end + 2,
            None => i + range(of, i)?,
        };
        proof! { assert(p.skip(next - i) =~= of@.skip(next as int)); }
        i = next;
        first = false;
    }
    None
}

/// The length of the item at a place that is no group; `None` where RE2 refuses
/// it.
#[verus_spec(r =>
    requires
        at < of@.len(),
    ensures
        match posix::item_len(of@.skip(at as int)) {
            Some(n) => r == Some(n as usize) && 0 < n && at + n <= of@.len(),
            None => r is None,
        },
)]
fn atom(of: &[char], at: usize) -> Option<usize> {
    match of[at] {
        '\\' => escape(of, at),
        '[' => {
            let open = if of.len() - at > 1 && of[at + 1] == '^' {
                2
            } else {
                1
            };
            proof! { assert(of@.skip(at as int).skip(open as int) =~= of@.skip(at + open)); }
            let end = posix_class_end(of, at + open)?;
            Some(end - at)
        }
        _ => Some(1),
    }
}

/// Writes the characters from here to there.
#[verus_spec(
    requires
        from <= to <= of@.len(),
    ensures
        final(into)@ == old(into)@ + of@.subrange(from as int, to as int),
)]
fn copy(into: &mut Vec<char>, of: &[char], from: usize, to: usize) {
    let mut i = from;
    proof! { assert(into@ =~= into@ + of@.subrange(from as int, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            into@ == old(into)@ + of@.subrange(from as int, i as int),
        decreases to - i
    ))]
    while i < to {
        into.push(of[i]);
        i += 1;
        proof! { assert(into@ =~= old(into)@ + of@.subrange(from as int, i as int)); }
    }
}

/// Writes the quantifiers of the item that is written from `start` on, and
/// gives where they end.
#[verus_spec(r =>
    requires
        at <= of@.len(),
        start <= old(made)@.len(),
    ensures
        at <= r <= of@.len(),
        final(made)@.len() >= start,
        ({
            let (written, rest) = posix::quantified(
                old(made)@.skip(start as int),
                of@.skip(at as int),
            );
            final(made)@ == old(made)@.take(start as int) + written && of@.skip(r as int) == rest
        }),
)]
fn quantifiers(of: &[char], at: usize, made: &mut Vec<char>, start: usize) -> usize {
    proof_decl! {
        let ghost item = made@.skip(start as int);
        let ghost before = made@.take(start as int);
    }
    proof! { assert(of@.len() == of.len()); }
    let size = quantifier(of, at);
    if size == 0 {
        proof! { assert(made@ =~= before + item); }
        return at;
    }
    // The last quantifier, where it is one character.
    let mut last = if size == 1 { Some(of[at]) } else { None };
    proof_decl! { let ghost mut said = of@.skip(at as int).take(size as int); }
    copy(made, of, at, at + size);
    let mut i = at + size;
    proof! {
        assert(of@.subrange(at as int, at + size) =~= said);
        assert(made@.skip(start as int) =~= item + said);
        assert(made@.take(start as int) =~= before);
        assert(of@.skip(at as int).skip(size as int) =~= of@.skip(i as int));
        assert(size == 1 ==> said =~= seq![of@[at as int]]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= of@.len(),
            start < made@.len(),
            made@.take(start as int) == before,
            of@.len() == of.len(),
            item == old(made)@.skip(start as int),
            before == old(made)@.take(start as int),
            last matches Some(c) ==> said == seq![c],
            last is None ==> said.len() != 1,
            posix::quantified(item, of@.skip(at as int)) == posix::stacked(
                made@.skip(start as int),
                said,
                of@.skip(i as int),
            ),
        decreases of@.len() - i
    ))]
    loop {
        let size = quantifier(of, i);
        if size == 0 {
            proof! { assert(made@ =~= before + made@.skip(start as int)); }
            return i;
        }
        proof_decl! {
            let ghost p = of@.skip(i as int);
            let ghost written = made@.skip(start as int);
        }
        proof! {
            assert(p.skip(size as int) =~= of@.skip(i + size));
            assert(p.take(size as int) =~= of@.subrange(i as int, i + size));
            assert(size == 1 ==> p.take(1) =~= seq![of@[i as int]]);
        }
        match last {
            Some(it) if size == 1 => {
                proof! { assert(seq![it][0] == it); }
                if of[i] != it {
                    // Two different ones are `*`.
                    made.pop();
                    made.push('*');
                    last = Some('*');
                    proof! {
                        assert(p.take(1)[0] == of@[i as int]);
                        said = seq!['*'];
                        assert(made@.skip(start as int) =~= written.drop_last().push('*'));
                        assert(made@.take(start as int) =~= before);
                    }
                }
            }
            _ => {
                let mut around = made.split_off(start);
                made.push('(');
                made.push('?');
                made.push(':');
                made.append(&mut around);
                made.push(')');
                copy(made, of, i, i + size);
                last = if size == 1 { Some(of[i]) } else { None };
                proof! {
                    said = p.take(size as int);
                    assert(made@.skip(start as int) =~= seq!['(', '?', ':'] + written + seq![')']
                        + said);
                    assert(made@.take(start as int) =~= before);
                }
            }
        }
        i += size;
    }
}

/// A pattern of `regex` as RE2 reads one outside of its POSIX mode: a quantifier
/// after a quantifier is one more there, and never makes the first lazy. `None`
/// for a pattern that the POSIX mode refuses.
#[verus_spec(r =>
    ensures
        match meaning::posix_regex(pattern@) {
            Some(of) => r matches Some(it) && it@ == of,
            None => r is None,
        },
)]
pub(super) fn of_posix(pattern: &str) -> Option<String> {
    let all = letters(pattern);
    let mut made: Vec<char> = Vec::new();
    // Where the groups that are open start.
    let mut groups: Vec<usize> = Vec::new();
    let mut i = 0;
    proof! {
        assert(all@.skip(0) =~= all@);
        match posix::level(all@) {
            Some((written, _)) => { assert(Seq::<char>::empty() + written =~= written); }
            None => {}
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == pattern@,
            i <= all@.len(),
            posix::within(groups@, made@),
            forall|k: int, l: int| 0 <= k < l < groups@.len() ==> groups@[k] < groups@[l],
            meaning::posix_regex(pattern@) == posix::resume(groups@, made@, all@.skip(i as int)),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! {
            let ghost p = all@.skip(i as int);
            let ghost was = made@;
            let ghost open = groups@;
        }
        let c = all[i];
        proof! {
            assert(p.skip(1) =~= all@.skip(i + 1));
            assert(p.len() > 1 ==> p[1] == all@[i + 1]);
        }
        if c == '|' {
            proof! {
                posix::lemma_resume_after(open, was, seq!['|'], p, p.skip(1));
                assert(was + seq!['|'] =~= was.push('|'));
            }
            made.push('|');
            i += 1;
        } else if c == ')' {
            proof! {
                assert(posix::level(p) == Some((Seq::<char>::empty(), p)));
                assert(was + Seq::<char>::empty() =~= was);
            }
            let start = groups.pop()?;
            made.push(')');
            proof! {
                assert(open[open.len() - 1] == start);
                assert(was.skip(start as int) + Seq::<char>::empty() + seq![')']
                    =~= made@.skip(start as int));
                assert(was.take(start as int) =~= made@.take(start as int));
            }
            i = quantifiers(&all, i + 1, &mut made, start);
            proof! {
                assert forall|k: int| 0 <= k < groups@.len() implies (#[trigger] groups@[k])
                    < made@.len() by {
                    assert(open[k] < open[open.len() - 1]);
                }
            }
        } else if c == '(' {
            if i + 1 < all.len() && all[i + 1] == '?' {
                proof! { posix::lemma_resume_item(open, was, p); }
                return None;
            }
            proof! { posix::lemma_resume_group(open, was, p, made.len()); }
            groups.push(made.len());
            made.push('(');
            i += 1;
        } else {
            proof! { posix::lemma_resume_item(open, was, p); }
            if quantifier(&all, i) > 0 {
                return None;
            }
            let size = atom(&all, i)?;
            let start = made.len();
            copy(&mut made, &all, i, i + size);
            proof! {
                assert(made@.skip(start as int) =~= p.take(size as int));
                assert(made@.take(start as int) =~= was);
                assert(p.skip(size as int) =~= all@.skip(i + size));
            }
            i = quantifiers(&all, i + size, &mut made, start);
        }
    }
    proof! {
        assert(all@.skip(i as int) =~= Seq::<char>::empty());
        assert(made@ + Seq::<char>::empty() =~= made@);
    }
    if !groups.is_empty() {
        return None;
    }
    Some(string(&made))
}

/// The text of some characters.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
fn string(of: &[char]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ == of@.take(i as int),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        out.push(of[i]);
        i += 1;
        proof! { assert(out@ =~= of@.take(i as int)); }
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Whether a path has no component, so that every path is under it.
#[verus_spec(r =>
    ensures
        r == meaning::is_root(path@),
)]
pub(super) fn has_no_component(path: &str) -> bool {
    let all = letters(path);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == path@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] all@[k] == '/',
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if all[i] != '/' {
            return false;
        }
        i += 1;
    }
    true
}

/// The text that the hexadecimal digits of `bcontains` say.
#[verus_verify]
#[derive(Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) enum Unhexed {
    /// Falco refuses them.
    Refused,
    /// The bytes are no text.
    NoText,
    Text(String),
}

/// The text whose bytes some hexadecimal digits are.
// unproved(library): `std` reads the bytes as a text
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match meaning::bytes_in(digits@) {
            meaning::Bytes::Refused => r is Refused,
            meaning::Bytes::NoText => r is NoText,
            meaning::Bytes::Text(of) => r matches Unhexed::Text(it) && it@ == of,
        },
)]
pub(super) fn unhexed(digits: &str) -> Unhexed {
    let nibble = |b: &u8| {
        char::from(*b)
            .to_digit(16)
            .and_then(|d| u8::try_from(d).ok())
    };
    let mut bytes = Vec::with_capacity(digits.len() / 2);
    for pair in digits.as_bytes().chunks(2) {
        let (Some(high), Some(low)) = (pair.first().and_then(nibble), pair.get(1).and_then(nibble))
        else {
            return Unhexed::Refused;
        };
        bytes.push(high << 4 | low);
    }
    String::from_utf8(bytes).map_or(Unhexed::NoText, Unhexed::Text)
}

verus! {

/// A piece as `globbed` has it.
spec fn piece_in(of: Piece) -> globbed::Piece {
    match of {
        Piece::Text(text) => globbed::Piece::Text(text@),
        Piece::Of(members) => globbed::Piece::Of(members@),
        Piece::Wild(run) => globbed::Piece::Wild(run_in(run)),
    }
}

/// A run as `globbed` has it.
spec fn run_in(of: Run) -> globbed::Run {
    globbed::Run { before: of.before, after: of.after, marks: of.marks as nat, but: views(of.but@) }
}

/// Some pieces as `globbed` has them.
spec fn seen(of: Seq<Piece>) -> Seq<globbed::Piece> {
    of.map_values(|one: Piece| piece_in(one))
}

proof fn lemma_seen(of: Seq<Piece>)
    ensures
        seen(of).len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> #[trigger] seen(of)[k] == piece_in(of[k]),
{
}

/// Whether a piece has no more `?` than so many.
spec fn marks_within(of: Piece, most: nat) -> bool {
    of matches Piece::Wild(run) ==> run.marks <= most
}

impl Listing {
    /// Whether these are the members that were read.
    spec fn lists(self, done: Seq<Member>) -> bool {
        &&& self.members@ == globbed::members_text(done)
        &&& self.beyond == exists|i: int| 0 <= i < done.len() && is_untold(#[trigger] done[i])
        &&& self.unsaid == exists|i: int| 0 <= i < done.len() && #[trigger] done[i] is Unsaid
        &&& self.cased == exists|i: int| 0 <= i < done.len() && globbed::cased(#[trigger] done[i])
        &&& self.slash == exists|i: int|
            0 <= i < done.len() && fnmatch::has(#[trigger] done[i], 0x2f, false)
    }
}

/// What one member more lists.
proof fn lemma_listed(done: Seq<Member>, one: Member)
    ensures
        globbed::members_text(done.push(one)) == globbed::members_text(done) + globbed::member_text(
            one,
        ),
        (exists|i: int| 0 <= i < done.push(one).len() && is_untold(#[trigger] done.push(one)[i]))
            == ((exists|i: int| 0 <= i < done.len() && is_untold(#[trigger] done[i])) || is_untold(
            one,
        )),
        (exists|i: int| 0 <= i < done.push(one).len() && #[trigger] done.push(one)[i] is Unsaid)
            == ((exists|i: int| 0 <= i < done.len() && #[trigger] done[i] is Unsaid)
            || one is Unsaid),
        (exists|i: int|
            0 <= i < done.push(one).len() && globbed::cased(#[trigger] done.push(one)[i])) == ((
        exists|i: int| 0 <= i < done.len() && globbed::cased(#[trigger] done[i])) || globbed::cased(
            one,
        )),
        (exists|i: int|
            0 <= i < done.push(one).len() && fnmatch::has(
                #[trigger] done.push(one)[i],
                0x2f,
                false,
            )) == ((exists|i: int|
            0 <= i < done.len() && fnmatch::has(#[trigger] done[i], 0x2f, false)) || fnmatch::has(
            one,
            0x2f,
            false,
        )),
{
    let all = done.push(one);
    assert(all.drop_last() =~= done);
    assert(all[done.len() as int] == one);
    assert forall|i: int| 0 <= i < done.len() implies done[i] == #[trigger] all[i] by {}
    assert forall|i: int| 0 <= i < done.len() implies #[trigger] done[i] == all[i] by {}
}

/// Whether a member is one no bracket is written with, in any place.
spec fn is_untold(of: Member) -> bool {
    of is Beyond || of is Unsaid
}

/// What is read in a bracket, behind some members.
spec fn prepended(done: Seq<Member>, behind: fnmatch::Bracket) -> fnmatch::Bracket
    decreases done.len(),
{
    if done.len() == 0 {
        behind
    } else {
        prepended(done.drop_last(), fnmatch::and(done.last(), behind))
    }
}

proof fn lemma_and(done: Seq<Member>, one: Member, behind: fnmatch::Bracket)
    ensures
        prepended(done, fnmatch::and(one, behind)) == prepended(done.push(one), behind),
{
    assert(done.push(one).drop_last() =~= done);
}

/// What the members before make of what is read behind them.
proof fn lemma_prepended(done: Seq<Member>, behind: fnmatch::Bracket)
    ensures
        match behind {
            fnmatch::Bracket::Ends(more, rest) => prepended(done, behind) == fnmatch::Bracket::Ends(
                done + more,
                rest,
            ),
            fnmatch::Bracket::Never(_) => prepended(done, behind) is Never,
            fnmatch::Bracket::Open => if exists|i: int|
                0 <= i < done.len() && #[trigger] done[i] is Unsaid {
                prepended(done, behind) is Never
            } else {
                prepended(done, behind) is Open
            },
        },
    decreases done.len(),
{
    if done.len() == 0 {
        if let fnmatch::Bracket::Ends(more, rest) = behind {
            assert(done + more =~= more);
        }
    } else {
        let (before, last) = (done.drop_last(), done.last());
        lemma_prepended(before, fnmatch::and(last, behind));
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] == done[i] by {}
        assert forall|i: int| 0 <= i < before.len() implies before[i] == #[trigger] done[i] by {}
        if let fnmatch::Bracket::Ends(more, rest) = behind {
            assert(before + (seq![last] + more) =~= done + more);
        }
    }
}

/// Whether the `[` at the head of a text is of the other characters.
spec fn negates(p: Text) -> bool {
    p.len() > 1 && (p[1] == '!' || p[1] == '^')
}

/// What is read behind the `[` at a place.
spec fn read_at(all: Text, from: int) -> fnmatch::Bracket {
    let p = all.skip(from);
    fnmatch::members(
        p.skip(
            if negates(p) {
                2int
            } else {
                1int
            },
        ),
        true,
    )
}

/// What `bracket` says of the `[` at a place.
spec fn brackets(all: Text, from: int, r: Bracket) -> bool {
    let read = read_at(all, from);
    let (of, rest) = (read->Ends_0, read->Ends_1);
    let ends = read is Ends && rest.len() < all.skip(from).len();
    match r {
        Bracket::Literal => read is Open,
        Bracket::Never => read is Never,
        Bracket::Beyond => ends && exists|i: int| 0 <= i < of.len() && is_untold(#[trigger] of[i]),
        Bracket::Set { negated, members, end, cased, slash } => {
            &&& ends
            &&& negated == negates(all.skip(from))
            &&& members@ == globbed::members_text(of)
            &&& from < end <= all.len()
            &&& rest == all.skip(end as int)
            &&& !(exists|i: int| 0 <= i < of.len() && is_untold(#[trigger] of[i]))
            &&& cased == (exists|i: int| 0 <= i < of.len() && globbed::cased(#[trigger] of[i]))
            &&& slash == (exists|i: int|
                0 <= i < of.len() && fnmatch::has(#[trigger] of[i], 0x2f, false))
        },
    }
}

/// One part of a glob, and the pieces behind it.
proof fn lemma_step(
    done: Seq<globbed::Piece>,
    p: Text,
    one: Part,
    taken: int,
    folds: bool,
    path: bool,
)
    requires
        0 < taken <= p.len(),
        fnmatch::parts(p) == fnmatch::before(one, fnmatch::parts(p.skip(taken))),
    ensures
        globbed::gathered_from(done, p, folds, path) == match globbed::added(
            done,
            one,
            folds,
            path,
        ) {
            Some(done) => globbed::gathered_from(done, p.skip(taken), folds, path),
            None => None,
        },
{
    if let Some(more) = fnmatch::parts(p.skip(taken)) {
        let of = seq![one] + more;
        assert(of[0] == one);
        assert(of.skip(1) =~= more);
    }
}

/// A bracket that is not said leaves the glob unwritten.
proof fn lemma_beyond(done: Seq<globbed::Piece>, all: Text, from: int, folds: bool, path: bool)
    requires
        0 <= from < all.len(),
        all[from] == '[',
        brackets(all, from, Bracket::Beyond),
    ensures
        globbed::gathered_from(done, all.skip(from), folds, path) is None,
{
    let p = all.skip(from);
    let negated = negates(p);
    let found = read_at(all, from);
    let of = found->Ends_0;
    let rest = found->Ends_1;
    let i = choose|i: int| 0 <= i < of.len() && is_untold(#[trigger] of[i]);
    assert(globbed::unwritten_member(of[i], negated, folds, path));
    assert(p[0] == '[');
    if let Some(more) = fnmatch::parts(rest) {
        let every = seq![Part::Of(negated, of)] + more;
        assert(every[0] == Part::Of(negated, of));
    }
}

/// A bracket that the C library reads no one way leaves the glob unwritten.
proof fn lemma_never(done: Seq<globbed::Piece>, all: Text, from: int, folds: bool, path: bool)
    requires
        0 <= from < all.len(),
        all[from] == '[',
        brackets(all, from, Bracket::Never),
    ensures
        globbed::gathered_from(done, all.skip(from), folds, path) is None,
{
    let p = all.skip(from);
    assert(p[0] == '[');
    if let Some(more) = fnmatch::parts(p.skip(1)) {
        let of = read_at(all, from)->Never_0;
        let every = seq![Part::Dangling(of)] + more;
        assert(every[0] == Part::Dangling(of));
    }
}

/// A bracket that ends.
proof fn lemma_set(
    done: Seq<globbed::Piece>,
    all: Text,
    from: int,
    negated: bool,
    members: Text,
    end: int,
    cased: bool,
    slash: bool,
    folds: bool,
    path: bool,
)
    requires
        0 <= from < all.len(),
        all[from] == '[',
        from < end <= all.len(),
        ({
            let read = read_at(all, from);
            let of = read->Ends_0;
            &&& read is Ends
            &&& read->Ends_1 == all.skip(end)
            &&& negated == negates(all.skip(from))
            &&& members == globbed::members_text(of)
            &&& forall|i: int| 0 <= i < of.len() ==> !is_untold(#[trigger] of[i])
            &&& cased == (exists|i: int| 0 <= i < of.len() && globbed::cased(#[trigger] of[i]))
            &&& slash == (exists|i: int|
                0 <= i < of.len() && fnmatch::has(#[trigger] of[i], 0x2f, false))
        }),
    ensures
        globbed::gathered_from(done, all.skip(from), folds, path) == if (folds && cased) || (path
            && !negated && slash) {
            None
        } else {
            globbed::gathered_from(
                if negated {
                    globbed::with_but(done, members)
                } else {
                    done.push(globbed::Piece::Of(members))
                },
                all.skip(end),
                folds,
                path,
            )
        },
{
    let p = all.skip(from);
    let found = read_at(all, from);
    let of = found->Ends_0;
    assert(p[0] == '[');
    assert(p.skip(end - from) =~= all.skip(end));
    if globbed::unwritten(of, negated, folds, path) {
        let i = choose|i: int|
            0 <= i < of.len() && globbed::unwritten_member(#[trigger] of[i], negated, folds, path);
        assert(!is_untold(of[i]));
        if folds && globbed::cased(of[i]) {
            assert(cased);
        } else {
            assert(fnmatch::has(of[i], 0x2f, false));
            assert(slash);
        }
    }
    if folds && cased {
        let i = choose|i: int| 0 <= i < of.len() && globbed::cased(#[trigger] of[i]);
        assert(globbed::unwritten_member(of[i], negated, folds, path));
    }
    if path && !negated && slash {
        let i = choose|i: int| 0 <= i < of.len() && fnmatch::has(#[trigger] of[i], 0x2f, false);
        assert(globbed::unwritten_member(of[i], negated, folds, path));
    }
    lemma_step(done, p, Part::Of(negated, of), end - from, folds, path);
}

/// Where a piece is not written, no more of them are.
proof fn lemma_unwritten(of: Seq<globbed::Piece>, n: int, path: bool)
    requires
        0 <= n <= of.len(),
        globbed::pieces_text(of.take(n), path) is None,
    ensures
        globbed::pieces_text(of, path) is None,
    decreases of.len() - n,
{
    if n < of.len() {
        assert(of.take(n + 1).drop_last() =~= of.take(n));
        lemma_unwritten(of, n + 1, path);
    } else {
        assert(of.take(n) =~= of);
    }
}

proof fn lemma_unwritten_component(of: Seq<Text>, n: int)
    requires
        0 <= n <= of.len(),
        globbed::components_text(of.take(n)) is None,
    ensures
        globbed::components_text(of) is None,
    decreases of.len() - n,
{
    if n < of.len() {
        assert(of.take(n + 1).drop_last() =~= of.take(n));
        lemma_unwritten_component(of, n + 1);
    } else {
        assert(of.take(n) =~= of);
    }
}

/// The components of a text behind the start of one.
pub(crate) open spec fn cut(now: Text, p: Text) -> Seq<Text>
    decreases p.len(),
{
    if p.len() == 0 {
        if now.len() > 0 {
            seq![now]
        } else {
            Seq::empty()
        }
    } else if p[0] != '/' {
        cut(now.push(p[0]), p.skip(1))
    } else if now.len() > 0 {
        seq![now] + cut(Seq::empty(), p.skip(1))
    } else {
        cut(now, p.skip(1))
    }
}

/// They are what `fnmatch` says the components are.
pub(crate) proof fn lemma_split(now: Text, p: Text)
    requires
        forall|i: int| 0 <= i < now.len() ==> #[trigger] now[i] != '/',
    ensures
        cut(now, p) == fnmatch::components(now + p),
    decreases p.len(),
{
    let whole = now + p;
    let by = seq!['/'];
    let there = |of: Text| of.len() > 0;
    broadcast use vstd::seq_lib::group_filter_ensures;

    if p.len() == 0 {
        assert(whole =~= now);
        lemma_no_slash(whole, 0);
        assert(split(whole, by) == seq![whole]);
        assert(seq![whole].drop_last() =~= Seq::<Text>::empty());
        reveal_with_fuel(Seq::filter, 3);
        assert(seq![whole].filter(there) =~= cut(now, p));
    } else if p[0] != '/' {
        assert(now.push(p[0]) + p.skip(1) =~= whole);
        lemma_split(now.push(p[0]), p.skip(1));
    } else {
        let n = now.len() as int;
        lemma_first_slash(whole, 0, n);
        assert(whole.take(n) =~= now);
        assert(whole.skip(n + 1) =~= p.skip(1));
        let rest = split(p.skip(1), by);
        assert(split(whole, by) == seq![now] + rest);
        lemma_split(Seq::empty(), p.skip(1));
        assert(Seq::<char>::empty() + p.skip(1) =~= p.skip(1));
        Seq::filter_distributes_over_add(seq![now], rest, there);
        reveal_with_fuel(Seq::filter, 3);
        assert(seq![now].drop_last() =~= Seq::<Text>::empty());
        if now.len() == 0 {
            assert(now =~= Seq::<char>::empty());
            assert(seq![now].filter(there) =~= Seq::<Text>::empty());
            assert(Seq::<Text>::empty() + rest.filter(there) =~= rest.filter(there));
        } else {
            assert(seq![now].filter(there) =~= seq![now]);
        }
    }
}

/// A text without a slash has none to be found.
proof fn lemma_no_slash(s: Text, from: nat)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != '/',
    ensures
        find(s, seq!['/'], from) is None,
    decreases s.len() + 1 - from,
{
    if from <= s.len() {
        if from < s.len() {
            assert(s.skip(from as int)[0] == s[from as int]);
        }
        assert(!starts(s.skip(from as int), seq!['/'])) by {
            if starts(s.skip(from as int), seq!['/']) {
                lemma_starts_slash(s.skip(from as int));
            }
        }
        lemma_no_slash(s, from + 1);
    }
}

proof fn lemma_starts_slash(s: Text)
    ensures
        starts(s, seq!['/']) == (s.len() > 0 && s[0] == '/'),
{
    if s.len() > 0 {
        assert(s.take(1) =~= seq![s[0]]);
        assert(seq![s[0]][0] == s[0]);
        assert(seq!['/'][0] == '/');
    }
}

proof fn lemma_first_slash(s: Text, from: nat, at: int)
    requires
        from <= at < s.len(),
        s[at] == '/',
        forall|i: int| 0 <= i < at ==> #[trigger] s[i] != '/',
    ensures
        find(s, seq!['/'], from) == Some(at as nat),
    decreases at - from,
{
    assert(s.skip(from as int)[0] == s[from as int]);
    lemma_starts_slash(s.skip(from as int));
    if from < at {
        lemma_first_slash(s, from + 1, at);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Unhexed, beyond_glob, has_no_component, of_glob, of_posix, under, unhexed};

    #[test]
    fn a_glob_is_fnmatch_without_path_names() {
        let of = |glob| of_glob(glob, false).unwrap_or_default();
        assert_eq!(of("/home/*/.ssh/?"), r"/home/.*/\.ssh/[\x00-\x7f]");
        assert_eq!(of("a[!b-d]**"), "a[^b-d].*");
        assert_eq!(of("a*[!b]"), "a.*[^b]");
        assert_eq!(of("a[!b]c"), "a[^b\u{80}-\u{10ffff}]c");
        assert_eq!(of(r"a\*[x"), r"a\*\[x");
        assert_eq!(of(r"s\ystemd"), "systemd");
        assert_eq!(of("[[:digit:]_-]z"), r"[0-9_\-]z");
        assert_eq!(of("[]a-c]"), r"[\]a-c]");
        assert_eq!(of("*?"), ".+");
        assert_eq!(of("??"), "(?:[\\x00-\\x7f][\\x00-\\x7f]|[\u{80}-\u{7ff}])");
        for refused in [
            "[é]",
            "[!a]?",
            "[c-a]",
            "[[:nope:]]",
            "???????",
            r"a\",
            r"[a\",
        ] {
            assert_eq!(of_glob(refused, false), None, "{refused}");
        }
    }

    /// What glibc 2.39 answers, asked with `fnmatch(glob, glob, 0)`: a bracket
    /// that stops behind the `-` of a range is not a `[` as a character.
    #[test]
    fn a_bracket_that_stops_in_a_range_is_not_written() {
        for finds_nothing in ["[0-", "x[a-", "[ab-", "a*[!a-", "[]-", "[--", r"[\a-"] {
            assert_eq!(of_glob(finds_nothing, false), None, "{finds_nothing}");
        }
        // It finds these where a member before the range is a `[`, and then as a
        // character: which, the pattern does not say.
        for either in ["[[-", "[![-", r"[\[a-"] {
            assert_eq!(of_glob(either, false), None, "{either}");
        }
        assert_eq!(of_glob("[-", false).as_deref(), Some(r"\[-"));
        assert_eq!(of_glob("[a-b", false).as_deref(), Some(r"\[a-b"));
        assert_eq!(of_glob("[a-b-", false).as_deref(), Some(r"\[a-b-"));
        assert_eq!(under("/a/x[a-"), None);
    }

    #[test]
    fn an_open_bracket_with_an_element_that_is_not_read_is_not_written() {
        for refused in ["[[:nope:]", "[[::]", "[[.a.]", "[[=a=]", "[[:a"] {
            assert_eq!(of_glob(refused, false), None, "{refused}");
        }
    }

    #[test]
    fn a_bracket_that_re2_folds_another_way_is_not_written_for_iglob() {
        for refused in [
            "[[:upper:]]",
            "[![:lower:]]",
            "[A-z]",
            "[0-z]",
            "[Z-a]",
            "x[@-B]",
        ] {
            assert_eq!(of_glob(refused, true), None, "{refused}");
            assert!(of_glob(refused, false).is_some(), "{refused}");
        }
        for written in [
            "[a-z]",
            "[A-Z]",
            "[a]",
            "[!A]",
            "[0-9_]",
            "[[:alpha:]]",
            "A[b]*",
        ] {
            assert_eq!(of_glob(written, true), of_glob(written, false), "{written}");
            assert!(of_glob(written, true).is_some(), "{written}");
        }
    }

    #[test]
    fn a_component_of_stars_takes_a_component_that_is_there() {
        assert_eq!(under("/tmp/*").as_deref(), Some("/*tmp/+[^/]+(/.*)?"));
        assert_eq!(under("/**/x").as_deref(), Some("/*[^/]+/+x(/.*)?"));
    }

    #[test]
    fn a_bracket_of_a_path_never_takes_a_slash() {
        for refused in ["/a[+-z]b", "/tmp/[[:punct:]]x", "/[[:graph:]]", "/x[.-0]"] {
            assert_eq!(under(refused), None, "{refused}");
        }
        for written in ["/a[a-z]", "/a[![:punct:]]", "/a[[:alpha:]]"] {
            assert!(under(written).is_some(), "{written}");
        }
    }

    #[test]
    fn a_mark_is_a_byte() {
        for glob in ["a?", "?*?", "[a]", "[!a]*", "a\\"] {
            assert!(beyond_glob(glob), "{glob}");
        }
        for glob in ["a*?", "?*", r"a\?", "[a", "*.d"] {
            assert!(!beyond_glob(glob), "{glob}");
        }
    }

    #[test]
    fn a_path_prefix_takes_whole_components() {
        assert_eq!(under("/var//run/").as_deref(), Some("/*var/+run(/.*)?"));
        assert_eq!(under("/usr/lib*").as_deref(), Some("/*usr/+lib[^/]*(/.*)?"));
        assert_eq!(under("/a/[!b]*").as_deref(), Some("/*a/+[^b/][^/]*(/.*)?"));
        assert_eq!(under("/a.b/(c)").as_deref(), Some(r"/*a\.b/+\(c\)(/.*)?"));
        assert_eq!(under("/a/[é]"), None);
    }

    #[test]
    fn a_path_of_slashes_has_no_component() {
        for root in ["", "/", "//"] {
            assert!(has_no_component(root), "{root}");
        }
        for path in ["/a", "a", "/ "] {
            assert!(!has_no_component(path), "{path}");
        }
    }

    #[test]
    fn digits_are_pairs_of_a_text() {
        assert_eq!(unhexed("48692e"), Unhexed::Text("Hi.".to_owned()));
        assert_eq!(unhexed("C3a9"), Unhexed::Text("\u{e9}".to_owned()));
        assert_eq!(unhexed(""), Unhexed::Text(String::new()));
        assert_eq!(unhexed("ff"), Unhexed::NoText);
        for refused in ["4", "486", "zz", "4g", "+1"] {
            assert_eq!(unhexed(refused), Unhexed::Refused, "{refused}");
        }
    }

    #[test]
    fn perl_syntax_is_beyond_posix() {
        for refused in [
            r"\d+",
            r"[\d]",
            "(?i)a",
            r"\z",
            r"\pL",
            r"\1",
            "[a-z-_]",
            "[a-z0-9-.]",
            "[a-b-c]",
            "[[:alpha:]-z]",
            r"[a-\x41-z]",
            "a)",
            "(a",
            "*a",
            "a|+",
            "[a",
            "a\\",
        ] {
            assert_eq!(of_posix(refused), None, "{refused}");
        }
        for same in [
            r"a\.\\d[0-9]+",
            "sha[(?]*1",
            "a{01}*b{1,02}",
            "a{1000000000}",
            "[-a][a-z0-9-][--z][[:alpha:]-]",
            "(a|b)*c{2}",
            "a{,2}",
            "[]a]?",
            "^*x",
        ] {
            assert_eq!(of_posix(same).as_deref(), Some(same));
        }
    }

    #[test]
    fn a_quantifier_after_a_quantifier_is_one_more() {
        let of = |regex| of_posix(regex).unwrap_or_default();
        assert_eq!(of("ax+?"), "ax*");
        assert_eq!(of("a**b"), "a*b");
        assert_eq!(of("(ab){2}?"), "(?:(ab){2})?");
        assert_eq!(of("x{2}{0}y"), "(?:x{2}){0}y");
        // A leading zero makes no count, so `}` is what is repeated.
        assert_eq!(of("a{01}{2}"), "a{01}{2}");
        // An escape is one item, however long.
        assert_eq!(of(r"\012{2}{3}"), r"(?:\012{2}){3}");
        assert_eq!(of(r"\x41{2}{3}"), r"(?:\x41{2}){3}");
        assert_eq!(of(r"\x{41}{2}"), r"\x{41}{2}");
        assert_eq!(of(r"\x{4A}+?"), r"\x{4A}*");
    }
}
