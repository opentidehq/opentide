//! A Sigma value as its characters and wildcards, and what the modifiers that rewrite a text make
//! of it: `windash`, `base64`, `base64offset` and the UTF-16 ones.
//!
//! Each function here is one of pySigma's: on `SigmaHQ`'s rules and on random values the two gave the
//! same texts (#4521).
//!
//! What is proved is that each is what `meaning` says of the value.

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Wildcards};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Sym, asks, asks_one, escapable, itself, open_end, open_start, written};

/// A part of a value.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Part {
    /// These characters.
    Text(String),
    /// `*`: any run of characters.
    Any,
    /// `?`: one character.
    One,
}

/// A value: its parts, no two texts next to each other.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct Pattern(pub(super) Vec<Part>);

/// How a pattern is compared, when one plain text says it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Shape {
    /// The whole field is the text.
    Whole,
    /// It starts with the text.
    Prefix,
    /// It ends with it.
    Suffix,
    /// It has it.
    Contains,
    /// Only a pattern says it.
    Glob,
}

/// The dashes that `windash` takes for one another.
const DASHES: [char; 5] = ['-', '/', '\u{2013}', '\u{2014}', '\u{2015}'];

/// The most dashes of one value that pySigma replaces.
const MOST_DASHES: usize = 3;

verus! {

/// What a part is, one by one.
pub(super) open spec fn part_syms(of: Part) -> Seq<Sym> {
    match of {
        Part::Text(text) => itself(text@),
        Part::Any => seq![Sym::Any],
        Part::One => seq![Sym::One],
    }
}

/// The text it is.
spec fn text_of(of: Part) -> Text {
    match of {
        Part::Text(text) => text@,
        _ => Seq::empty(),
    }
}

/// What some parts are.
pub(super) open spec fn syms(of: Seq<Part>) -> Seq<Sym>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        syms(of.drop_last()) + part_syms(of.last())
    }
}

/// Whether no text among them is empty, and no two are next to each other: so
/// one value has one list of parts.
pub(super) open spec fn tidy(of: Seq<Part>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> ((#[trigger] of[i]) matches Part::Text(t) ==> t@.len() > 0)
    &&& forall|i: int| 0 < i < of.len() ==> !((#[trigger] of[i]) is Text && of[i - 1] is Text)
}

impl Pattern {
    /// The value it is.
    pub(super) open spec fn syms(self) -> Seq<Sym> {
        syms(self.0@)
    }

    /// Whether its parts are as they should be.
    pub(super) open spec fn wf(self) -> bool {
        tidy(self.0@)
    }
}

/// One part more.
proof fn lemma_pushed(of: Seq<Part>, one: Part)
    ensures
        syms(of.push(one)) == syms(of) + part_syms(one),
{
    assert(of.push(one).drop_last() =~= of);
}

/// One part before the others.
proof fn lemma_put_first(one: Part, of: Seq<Part>)
    ensures
        syms(seq![one] + of) == part_syms(one) + syms(of),
    decreases of.len(),
{
    let all = seq![one] + of;
    if of.len() == 0 {
        assert(all.drop_last() =~= Seq::empty());
        assert(syms(all.drop_last()) =~= Seq::empty());
        assert(syms(all) =~= part_syms(one) + syms(of));
    } else {
        lemma_put_first(one, of.drop_last());
        assert(all.drop_last() =~= seq![one] + of.drop_last());
        assert(syms(all) =~= part_syms(one) + syms(of));
    }
}

/// Its first and its last are those of its parts, and it is empty where there
/// is none.
proof fn lemma_ends(of: Seq<Part>)
    requires
        tidy(of),
    ensures
        of.len() == 0 <==> syms(of).len() == 0,
        of.len() > 0 ==> syms(of)[0] == part_syms(of[0])[0] && syms(of).last() == part_syms(
            of.last(),
        ).last() && syms(of).len() >= part_syms(of[0]).len(),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        assert(tidy(less)) by {
            assert forall|i: int| 0 <= i < less.len() implies ((#[trigger] less[i]) matches Part::Text(t)
                ==> t@.len() > 0) by {
                assert(less[i] == of[i]);
            }
            assert forall|i: int| 0 < i < less.len() implies !((#[trigger] less[i]) is Text
                && less[i - 1] is Text) by {
                assert(less[i] == of[i] && less[i - 1] == of[i - 1]);
            }
        }
        lemma_ends(less);
        assert(part_syms(of.last()).len() > 0) by {
            assert(of[of.len() - 1] == of.last());
        }
        if less.len() > 0 {
            assert(less[0] == of[0]);
        }
    }
}

/// How a module's pattern writes a value.
pub(super) open spec fn shown_as(of: Seq<Sym>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        shown_as(of.drop_last()) + one_shown(of.last())
    }
}

/// The same of one character or wildcard.
pub(super) open spec fn one_shown(of: Sym) -> Text {
    match of {
        Sym::Any => seq!['*'],
        Sym::One => seq!['?'],
        Sym::Is(c) => if escapable(c) {
            seq!['\\', c]
        } else {
            seq![c]
        },
    }
}

/// What stands before a text that is written so is read apart from it.
proof fn lemma_shown_reads(of: Seq<Sym>, rest: Text, case: Case)
    ensures
        pieces(shown_as(of) + rest, Wildcards::StarMark, case) == asks(of, case) + pieces(
            rest,
            Wildcards::StarMark,
            case,
        ),
    decreases of.len(),
{
    let w = Wildcards::StarMark;
    if of.len() == 0 {
        assert(shown_as(of) + rest =~= rest);
        assert(asks(of, case) + pieces(rest, w, case) =~= pieces(rest, w, case));
    } else {
        let (less, last) = (of.drop_last(), of.last());
        let one = one_shown(last);
        lemma_shown_reads(less, one + rest, case);
        assert(shown_as(of) + rest =~= shown_as(less) + (one + rest));
        let all = one + rest;
        assert(all.skip(one.len() as int) =~= rest);
        assert(pieces(all, w, case) =~= seq![asks_one(last, case)] + pieces(rest, w, case));
        assert(asks(of, case) =~= asks(less, case) + seq![asks_one(last, case)]);
        assert(asks(less, case) + (seq![asks_one(last, case)] + pieces(rest, w, case)) =~= asks(
            of,
            case,
        ) + pieces(rest, w, case));
    }
}

/// The definition reads a value's pattern as what the value asks.
pub(super) proof fn lemma_shown(of: Seq<Sym>, case: Case)
    ensures
        pieces(shown_as(of), Wildcards::StarMark, case) == asks(of, case),
{
    let none = Seq::<char>::empty();
    lemma_shown_reads(of, none, case);
    assert(shown_as(of) + none =~= shown_as(of));
    assert(pieces(none, Wildcards::StarMark, case) =~= Seq::empty());
    assert(asks(of, case) + Seq::<Piece>::empty() =~= asks(of, case));
}

/// What some texts written so are together.
proof fn lemma_shown_joined(a: Seq<Sym>, b: Seq<Sym>)
    ensures
        shown_as(a + b) == shown_as(a) + shown_as(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(shown_as(a) + shown_as(b) =~= shown_as(a));
    } else {
        lemma_shown_joined(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(shown_as(a + b) =~= shown_as(a) + shown_as(b));
    }
}

/// What is still to be read, where the character before is a backslash.
spec fn pending(escaping: bool) -> Text {
    if escaping {
        seq!['\\']
    } else {
        Seq::empty()
    }
}

/// What one character more of a text says, after a backslash or not, and whether
/// it is a backslash that is still to be read.
spec fn stepped(escaping: bool, c: char) -> (Seq<Sym>, bool) {
    if escaping && escapable(c) {
        (seq![Sym::Is(c)], false)
    } else {
        let before = if escaping {
            seq![Sym::Is('\\')]
        } else {
            Seq::empty()
        };
        if c == '\\' {
            (before, true)
        } else if c == '*' {
            (before.push(Sym::Any), false)
        } else if c == '?' {
            (before.push(Sym::One), false)
        } else {
            (before.push(Sym::Is(c)), false)
        }
    }
}

/// A text is read one character after the other.
proof fn lemma_written(escaping: bool, rest: Text)
    requires
        rest.len() > 0,
    ensures
        ({
            let (said, still) = stepped(escaping, rest[0]);
            written(pending(escaping) + rest) =~= said + written(pending(still) + rest.skip(1))
        }),
{
    let (c, more) = (rest[0], rest.skip(1));
    assert(pending(false) + more =~= more);
    assert(pending(false) + rest =~= rest);
    if c == '\\' {
        assert(pending(true) + more =~= rest);
    }
    if escaping {
        let all = pending(true) + rest;
        assert(all.skip(1) =~= rest);
        assert(all.skip(2) =~= more);
        assert(all[0] == '\\' && all[1] == c);
        if escapable(c) {
            assert(written(all) == seq![Sym::Is(c)] + written(more));
        } else {
            assert(written(all) == seq![Sym::Is('\\')] + written(rest));
        }
    }
}

/// The value of a few parts.
proof fn lemma_few(of: Seq<Part>)
    requires
        tidy(of),
    ensures
        of.len() == 0 ==> syms(of) =~= Seq::empty(),
        of.len() == 1 ==> syms(of) =~= part_syms(of[0]),
        of.len() == 2 ==> syms(of) =~= part_syms(of[0]) + part_syms(of[1]),
        of.len() == 3 ==> syms(of) =~= part_syms(of[0]) + part_syms(of[1]) + part_syms(of[2]),
        !(of.len() == 0 || of.len() == 1 && of[0] is Text) ==> exists|i: int|
            0 <= i < syms(of).len() && !((#[trigger] syms(of)[i]) is Is),
{
    reveal_with_fuel(syms, 4);
    if of.len() == 1 && !(of[0] is Text) {
        assert(!(syms(of)[0] is Is));
    }
    if of.len() > 1 {
        let n = if of[0] is Text {
            1int
        } else {
            0int
        };
        assert(!(of[1] is Text && of[0] is Text));
        lemma_wild(of, n);
    }
}

/// A wildcard among the parts is one of the value.
proof fn lemma_wild(of: Seq<Part>, n: int)
    requires
        0 <= n < of.len(),
        !(of[n] is Text),
    ensures
        exists|i: int| 0 <= i < syms(of).len() && !((#[trigger] syms(of)[i]) is Is),
    decreases of.len(),
{
    let less = of.drop_last();
    if n == of.len() - 1 {
        assert(!(syms(of)[syms(less).len() as int] is Is));
    } else {
        lemma_wild(less, n);
        let i = choose|i: int| 0 <= i < syms(less).len() && !((#[trigger] syms(less)[i]) is Is);
        assert(syms(of)[i] == syms(less)[i]);
    }
}

/// Which plain text a shape stands for.
pub(super) open spec fn shaped(shape: Shape, text: Text) -> Seq<Sym> {
    match shape {
        Shape::Prefix => itself(text).push(Sym::Any),
        Shape::Suffix => seq![Sym::Any] + itself(text),
        Shape::Contains => (seq![Sym::Any] + itself(text)).push(Sym::Any),
        _ => itself(text),
    }
}

} // verus!

#[verus_verify]
impl Pattern {
    /// The value of a text as a rule writes it. A backslash makes a `*`, a `?` or a backslash after
    /// it a plain character, and is one itself before any other.
    #[verus_spec(r =>
        ensures
            r.syms() == written(text@),
            r.wf(),
    )]
    pub(super) fn read(text: &str) -> Self {
        let mut of = Self(Vec::new());
        // Whether the character before is a backslash that is still to be read.
        let mut escaping = false;
        proof! {
            assert(text@.skip(0) =~= text@);
            assert(syms(of.0@) + written(text@) =~= written(text@));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == text@,
                of.wf(),
                of.syms() + written(pending(escaping) + text@.skip(iter.index() as int)) == written(text@),
        ))]
        for c in text.chars() {
            proof! {
                let rest = text@.skip(iter.index() as int);
                assert(rest[0] == c);
                assert(rest.skip(1) =~= text@.skip(iter.index() as int + 1));
                lemma_written(escaping, rest);
                let (said, still) = stepped(escaping, c);
                assert(of.syms() + (said + written(pending(still) + rest.skip(1))) =~= (of.syms() + said) + written(pending(still) + rest.skip(1)));
            }
            escaping = of.step(escaping, c);
        }
        if escaping {
            of.push('\\');
        }
        proof! {
            let none = text@.skip(text@.len() as int);
            assert(none =~= Seq::empty());
            assert(pending(false) + none =~= Seq::empty());
            assert(pending(true) + none =~= seq!['\\']);
            assert(seq!['\\'].skip(1) =~= Seq::empty());
            assert(written(seq!['\\']) =~= seq![Sym::Is('\\')] + written(Seq::empty()));
            assert(written(seq!['\\']) =~= seq![Sym::Is('\\')]);
            assert(of.syms() =~= written(text@));
        }
        of
    }

    /// Reads one character more, and whether it is a backslash that is still to be read.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == stepped(escaping, c).1,
            final(self).syms() == old(self).syms() + stepped(escaping, c).0,
    )]
    fn step(&mut self, escaping: bool, c: char) -> bool {
        proof_decl! { let ghost was = self.syms(); }
        if escaping {
            if c == '*' || c == '?' || c == '\\' {
                self.push(c);
                proof! { assert(self.syms() =~= was + stepped(escaping, c).0); }
                return false;
            }
            self.push('\\');
        }
        if c == '*' {
            self.one_more(Part::Any);
        } else if c == '?' {
            self.one_more(Part::One);
        } else if c != '\\' {
            self.push(c);
        }
        proof! { assert(self.syms() =~= was + stepped(escaping, c).0); }
        c == '\\'
    }

    /// A text without wildcards.
    #[verus_spec(r =>
        ensures
            r.syms() == itself(text@),
            r.wf(),
    )]
    pub(super) fn plain(text: &str) -> Self {
        let mut of = Self(Vec::new());
        proof! { assert(itself(text@) =~= Seq::empty() || text@.len() > 0); }
        if !text.is_empty() {
            of.one_more(Part::Text(text.to_owned()));
        }
        proof! { assert(of.syms() =~= itself(text@)); }
        of
    }

    /// Adds a part.
    #[verus_spec(
        requires
            old(self).wf(),
            one matches Part::Text(t) ==> t@.len() > 0 && (old(self).0@.len() == 0 || !(old(self).0@.last() is Text)),
        ensures
            final(self).wf(),
            final(self).syms() == old(self).syms() + part_syms(one),
    )]
    fn one_more(&mut self, one: Part) {
        proof! { lemma_pushed(self.0@, one); }
        self.0.push(one);
    }

    /// Adds a character to the text at its end.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).syms() == old(self).syms().push(Sym::Is(c)),
    )]
    fn push(&mut self, c: char) {
        proof_decl! { let ghost was = self.0@; }
        let mut text = match self.0.pop() {
            Some(Part::Text(text)) => text,
            Some(other) => {
                self.0.push(other);
                String::new()
            }
            None => String::new(),
        };
        proof_decl! { let ghost (less, before) = (self.0@, text@); }
        proof! {
            assert(syms(was) =~= syms(less) + itself(before)) by {
                if was.len() > 0 && was.last() is Text {
                    assert(less =~= was.drop_last());
                } else {
                    assert(less =~= was);
                }
            }
            assert(tidy(less)) by {
                assert forall|i: int| 0 <= i < less.len() implies ((#[trigger] less[i]) matches Part::Text(t) ==> t@.len() > 0) by {
                    assert(less[i] == was[i]);
                }
                assert forall|i: int| 0 < i < less.len() implies !((#[trigger] less[i]) is Text && less[i - 1] is Text) by {
                    assert(less[i] == was[i] && less[i - 1] == was[i - 1]);
                }
            }
            assert(less.len() > 0 ==> !(less.last() is Text)) by {
                if was.len() > 0 && was.last() is Text && less.len() > 0 {
                    assert(!(was[was.len() - 1] is Text && was[was.len() - 2] is Text));
                }
            }
        }
        text.push(c);
        self.one_more(Part::Text(text));
        proof! {
            assert(itself(before.push(c)) =~= itself(before).push(Sym::Is(c)));
            assert(self.syms() =~= syms(was).push(Sym::Is(c)));
        }
    }

    /// Whether it is the empty text.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == (self.syms().len() == 0),
    )]
    pub(super) fn is_empty(&self) -> bool {
        proof! { lemma_ends(self.0@); }
        self.0.is_empty()
    }

    /// Its text, where it has no wildcard.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r matches Some(t) ==> self.syms() == itself(t@),
            r is None ==> exists|i: int| 0 <= i < self.syms().len() && !((#[trigger] self.syms()[i]) is Is),
    )]
    pub(super) fn as_plain(&self) -> Option<&str> {
        match self.shape() {
            (Shape::Whole, text) => Some(text),
            _ => None,
        }
    }

    /// The same with anything before it.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.syms() == open_start(self.syms()),
            r.wf(),
    )]
    pub(super) fn open_start(self) -> Self {
        let mut of = self;
        proof! { lemma_ends(of.0@); }
        if !matches!(of.0.first(), Some(Part::Any)) {
            proof! { lemma_put_first(Part::Any, of.0@); }
            proof_decl! { let ghost was = of.0@; }
            of.0.insert(0, Part::Any);
            proof! {
                assert(of.0@ =~= seq![Part::Any] + was);
                assert forall|i: int| 0 < i < of.0@.len() implies !((#[trigger] of.0@[i]) is Text && of.0@[i - 1] is Text) by {
                    if i > 1 {
                        assert(of.0@[i] == was[i - 1] && of.0@[i - 1] == was[i - 2]);
                    }
                }
                assert forall|i: int| 0 <= i < of.0@.len() implies ((#[trigger] of.0@[i]) matches Part::Text(t) ==> t@.len() > 0) by {
                    if i > 0 {
                        assert(of.0@[i] == was[i - 1]);
                    }
                }
            }
        }
        of
    }

    /// The same with anything after it.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.syms() == open_end(self.syms()),
            r.wf(),
    )]
    pub(super) fn open_end(self) -> Self {
        let mut of = self;
        proof! { lemma_ends(of.0@); }
        if !matches!(of.0.last(), Some(Part::Any)) {
            proof_decl! { let ghost was = of.syms(); }
            of.one_more(Part::Any);
            proof! { assert(of.syms() =~= was.push(Sym::Any)); }
        }
        of
    }

    /// How it is compared, and with which text.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            !(r.0 is Glob) ==> self.syms() == shaped(r.0, r.1@),
            !(r.0 is Whole) ==> exists|i: int| 0 <= i < self.syms().len() && !((#[trigger] self.syms()[i]) is Is),
    )]
    pub(super) fn shape(&self) -> (Shape, &str) {
        proof! {
            lemma_few(self.0@);
            assert(self.syms() == syms(self.0@));
            if !(self.0@.len() == 0 || self.0@.len() == 1 && self.0@[0] is Text) {
                let i = choose|i: int| 0 <= i < syms(self.0@).len() && !((#[trigger] syms(self.0@)[i]) is Is);
                assert(!(self.syms()[i] is Is));
            }
            reveal_strlit("");
            assert(itself(""@) =~= Seq::empty());
            if self.0@.len() == 2 && self.0@[0] is Text {
                let text = text_of(self.0@[0]);
                assert(itself(text).push(Sym::Any) =~= itself(text) + seq![Sym::Any]);
            }
            if self.0@.len() == 3 && self.0@[1] is Text {
                let text = text_of(self.0@[1]);
                assert((seq![Sym::Any] + itself(text)).push(Sym::Any) =~= seq![Sym::Any] + itself(text) + seq![Sym::Any]);
            }
        }
        match self.0.as_slice() {
            [] => (Shape::Whole, ""),
            [Part::Text(t)] => (Shape::Whole, t),
            [Part::Text(t), Part::Any] => (Shape::Prefix, t),
            [Part::Any, Part::Text(t)] => (Shape::Suffix, t),
            [Part::Any, Part::Text(t), Part::Any] => (Shape::Contains, t),
            _ => (Shape::Glob, ""),
        }
    }

    /// As a module's `glob` writes it.
    #[verus_spec(r =>
        ensures
            r@ == shown_as(self.syms()),
    )]
    pub(super) fn glob(&self) -> String {
        let mut out = String::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.0@.len(),
                out@ == shown_as(syms(self.0@.take(n as int))),
            decreases self.0@.len() - n
        ))]
        while n < self.0.len() {
            proof! {
                let (all, k) = (self.0@, n as int);
                assert(all.take(k + 1) =~= all.take(k).push(all[k]));
                lemma_pushed(all.take(k), all[k]);
                lemma_shown_joined(syms(all.take(k)), part_syms(all[k]));
            }
            match &self.0[n] {
                Part::Any => {
                    out.push('*');
                    proof! { reveal_with_fuel(shown_as, 3); assert(part_syms(Part::Any).drop_last() =~= Seq::empty()); }
                }
                Part::One => {
                    out.push('?');
                    proof! { reveal_with_fuel(shown_as, 3); assert(part_syms(Part::One).drop_last() =~= Seq::empty()); }
                }
                Part::Text(text) => write(&mut out, text),
            }
            proof! { assert(out@ =~= shown_as(syms(self.0@.take(n + 1)))); }
            n += 1;
        }
        proof! { assert(self.0@.take(n as int) =~= self.0@); }
        out
    }

}

impl Pattern {
    /// Whether how letter case is ignored can change what it matches. A folding turns no other
    /// character into one of ASCII that is not a letter, so a text of those alone is found alike
    /// under each; it may change how many characters there are, which a `?` counts.
    pub(super) fn has_case(&self) -> bool {
        self.0.iter().any(|part| match part {
            Part::Any => false,
            Part::One => true,
            Part::Text(text) => text
                .chars()
                .any(|c| c.is_ascii_alphabetic() || !c.is_ascii()),
        })
    }

    fn each_text(&self, with: impl Fn(&str) -> String) -> Self {
        Self(
            self.0
                .iter()
                .map(|part| match part {
                    Part::Text(text) => Part::Text(with(text)),
                    other => other.clone(),
                })
                .collect(),
        )
    }

    /// Every dash `windash` knows, written `-`.
    pub(super) fn one_dash(&self) -> Self {
        self.each_text(|text| text.replace(DASHES, "-"))
    }

    /// The values pySigma makes of it for `windash`: a `-` or `/` that starts a word, and has no
    /// word before it, as each of the five. With `any`, as the specification has it: every dash as
    /// each of them. `None` past three of them, which pySigma refuses.
    pub(super) fn windash(&self, any: bool) -> Option<Vec<Self>> {
        let mut made: Vec<Vec<Part>> = vec![Vec::new()];
        let mut found = 0;
        for part in &self.0 {
            let Part::Text(text) = part else {
                for of in &mut made {
                    of.push(part.clone());
                }
                continue;
            };
            let mut texts = vec![String::new()];
            let mut before = None;
            let mut rest = text.chars().peekable();
            while let Some(c) = rest.next() {
                let starts = matches!(c, '-' | '/')
                    && !before.is_some_and(is_word)
                    && rest.peek().copied().is_some_and(is_word);
                if starts || (any && DASHES.contains(&c)) {
                    found += 1;
                    if found > MOST_DASHES {
                        return None;
                    }
                    texts = texts
                        .iter()
                        .flat_map(|t| DASHES.iter().map(move |dash| format!("{t}{dash}")))
                        .collect();
                } else {
                    for text in &mut texts {
                        text.push(c);
                    }
                }
                before = Some(c);
            }
            made = made
                .iter()
                .flat_map(|of| {
                    texts.iter().map(move |text| {
                        let mut of = of.clone();
                        of.push(Part::Text(text.clone()));
                        of
                    })
                })
                .collect();
        }
        Some(made.into_iter().map(Self).collect())
    }

    /// How many of its characters are dashes `windash` knows.
    pub(super) fn dashes(&self) -> usize {
        self.0
            .iter()
            .map(|part| match part {
                Part::Text(text) => text.matches(DASHES).count(),
                _ => 0,
            })
            .sum()
    }

    /// The text with a NUL beside each character, as a UTF-16 text of ASCII is when its bytes are
    /// read one by one. `None` for any other text.
    pub(super) fn wide(&self, high_first: bool) -> Option<Self> {
        let ascii = self.0.iter().all(|part| match part {
            Part::Text(text) => text.is_ascii(),
            _ => true,
        });
        ascii.then(|| {
            self.each_text(|text| {
                text.chars()
                    .flat_map(|c| if high_first { ['\0', c] } else { [c, '\0'] })
                    .collect()
            })
        })
    }
}

/// Writes a text into a pattern, each wildcard and backslash of it as itself.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + shown_as(itself(text@)),
)]
fn write(out: &mut String, text: &str) {
    proof_decl! { let ghost was = out@; }
    proof! { assert(itself(text@.take(0)) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@ =~= was + shown_as(itself(text@.take(iter.index() as int))),
    ))]
    for c in text.chars() {
        proof! {
            let k = iter.index() as int;
            let more = itself(text@.take(k + 1));
            assert(more.drop_last() =~= itself(text@.take(k)));
            assert(more.last() == Sym::Is(c));
        }
        if c == '*' || c == '?' || c == '\\' {
            out.push('\\');
        }
        out.push(c);
    }
    proof! { assert(text@.take(text@.len() as int) =~= text@); }
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// How the bytes of a text are made before Base64 encodes them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Encoding {
    /// `utf16le`, `wide`.
    LittleEndian,
    /// `utf16be`.
    BigEndian,
    /// `utf16`: little endian after a byte order mark.
    Marked,
}

/// The bytes of a text.
pub(super) fn bytes(text: &str, encoding: Option<Encoding>) -> Vec<u8> {
    match encoding {
        None => text.as_bytes().to_vec(),
        Some(Encoding::BigEndian) => text.encode_utf16().flat_map(u16::to_be_bytes).collect(),
        Some(Encoding::LittleEndian) => text.encode_utf16().flat_map(u16::to_le_bytes).collect(),
        Some(Encoding::Marked) => [0xFF, 0xFE]
            .into_iter()
            .chain(text.encode_utf16().flat_map(u16::to_le_bytes))
            .collect(),
    }
}

/// Base64, padded.
pub(super) fn base64(of: &[u8]) -> String {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(of.len().div_ceil(3) * 4);
    for three in of.chunks(3) {
        let byte = |n: usize| u32::from(three.get(n).copied().unwrap_or(0));
        let bits = byte(0) << 16 | byte(1) << 8 | byte(2);
        for n in 0..4 {
            if n > three.len() {
                out.push('=');
                continue;
            }
            let digit = (bits >> (18 - 6 * n)) & 0x3F;
            let at = usize::try_from(digit).unwrap_or(0);
            out.push(DIGITS.get(at).copied().map_or('=', char::from));
        }
    }
    out
}

/// What of a text's Base64 is the same whatever stands around the text, for each of the three
/// places it may start at in a group of three bytes.
pub(super) fn base64_offsets(of: &[u8]) -> [String; 3] {
    [0_usize, 1, 2].map(|before| {
        let padded: Vec<u8> = std::iter::repeat_n(b' ', before)
            .chain(of.iter().copied())
            .collect();
        let whole = base64(&padded);
        let start = [0, 2, 3].get(before).copied().unwrap_or(0);
        // The last characters hold bits of what follows, unless the text fills its last group.
        let end = match padded.len() % 3 {
            0 => 0,
            1 => 3,
            _ => 2,
        };
        whole
            .get(start..whole.len().saturating_sub(end))
            .unwrap_or_default()
            .to_owned()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(of: &str) -> Part {
        Part::Text(of.to_owned())
    }

    #[test]
    fn a_backslash_escapes_a_wildcard_and_itself_alone() {
        let read = |of| Pattern::read(of).0;
        assert_eq!(read(r"\cmd.exe"), [text(r"\cmd.exe")]);
        assert_eq!(read(r"a\*b"), [text("a*b")]);
        assert_eq!(read(r"a\\*b"), [text(r"a\"), Part::Any, text("b")]);
        assert_eq!(read(r"a\\\*?"), [text(r"a\*"), Part::One]);
        assert_eq!(read(r"a\"), [text(r"a\")]);
        assert_eq!(Pattern::read(r"\\srv\*?*").glob(), r"\\srv\*?*");
        assert_eq!(Pattern::read(r"C:\x*y").glob(), r"C:\\x*y");
    }

    #[test]
    fn a_wildcard_at_the_ends_alone_needs_no_glob() {
        let shape = |of| Pattern::read(of).shape().0;
        assert_eq!(shape("ab"), Shape::Whole);
        assert_eq!(shape("ab*"), Shape::Prefix);
        assert_eq!(shape("*ab"), Shape::Suffix);
        assert_eq!(shape("*ab*"), Shape::Contains);
        assert_eq!(shape("*"), Shape::Glob);
        assert_eq!(shape("a*b"), Shape::Glob);
        assert_eq!(shape("*a?"), Shape::Glob);
    }

    #[test]
    fn a_dash_is_replaced_where_a_word_starts() {
        let made = |of: &str| {
            Pattern::read(of).windash(false).map(|all| {
                all.iter()
                    .map(|p| p.as_plain().unwrap_or_default().to_owned())
                    .collect::<Vec<_>>()
            })
        };
        assert_eq!(
            made(" -a-b "),
            Some(
                [" -a-b ", " /a-b ", " –a-b ", " —a-b ", " ―a-b "]
                    .map(str::to_owned)
                    .to_vec()
            )
        );
        assert_eq!(made("a - b"), Some(vec!["a - b".to_owned()]));
        assert_eq!(made("-a /b").map(|all| all.len()), Some(25));
        assert_eq!(made("-a -b -c -d"), None);
        assert_eq!(
            Pattern::read("a-b").windash(true).map(|all| all.len()),
            Some(5)
        );
    }

    #[test]
    fn base64_is_that_of_the_bytes() {
        assert_eq!(base64(b""), "");
        assert_eq!(base64(b"a"), "YQ==");
        assert_eq!(base64(b"ab"), "YWI=");
        assert_eq!(base64(b"foobar"), "Zm9vYmFy");
        assert_eq!(
            base64_offsets(b"foobar"),
            ["Zm9vYmFy", "Zvb2Jhc", "mb29iYX"]
        );
        assert_eq!(base64(&bytes("é", Some(Encoding::Marked))), "//7pAA==");
        assert_eq!(base64(&bytes("a", Some(Encoding::BigEndian))), "AGE=");
        assert_eq!(base64(&bytes("a", Some(Encoding::LittleEndian))), "YQA=");
    }
}
