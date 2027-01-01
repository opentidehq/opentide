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
use super::meaning::{
    self, Bytes, Sym, asks, asks_one, byte, bytes_of, cased, dashed, digit, digits, escapable,
    has_placeholder, is_dash, is_placeholder, itself, letter_or_digit, of_ascii, of_word, open_end,
    open_start, permuted, replaced, replaces, six, unit_bytes, wide, wide_bytes, written,
};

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

#[verus_verify]
impl Pattern {
    /// The same again.
    #[verus_spec(r =>
        ensures
            r.0@ =~= self.0@,
    )]
    pub(super) fn again(&self) -> Self {
        let mut of = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.0@.len(),
                of@ =~= self.0@.take(n as int),
            decreases self.0@.len() - n
        ))]
        while n < self.0.len() {
            of.push(match &self.0[n] {
                Part::Text(text) => Part::Text(text.clone()),
                Part::Any => Part::Any,
                Part::One => Part::One,
            });
            n += 1;
        }
        Self(of)
    }
}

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

/// The most dashes of one value that pySigma replaces.
#[verus_verify]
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
    &&& forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches Part::Text(t) ==> t@.len() > 0)
    &&& forall|i: int| 0 < i < of.len() ==> !((#[trigger] of[i]) is Text && of[i - 1] is Text)
}

/// How parts are compared.
pub(super) open spec fn shape_of(of: Seq<Part>) -> Shape {
    if of.len() == 0 || of.len() == 1 && of[0] is Text {
        Shape::Whole
    } else if of.len() == 2 && of[0] is Text && of[1] is Any {
        Shape::Prefix
    } else if of.len() == 2 && of[0] is Any && of[1] is Text {
        Shape::Suffix
    } else if of.len() == 3 && of[0] is Any && of[1] is Text && of[2] is Any {
        Shape::Contains
    } else {
        Shape::Glob
    }
}

impl Pattern {
    /// How it is compared.
    pub(super) open spec fn shape_is(self) -> Shape {
        shape_of(self.0@)
    }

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
            assert forall|i: int| 0 <= i < less.len() implies ((
            #[trigger] less[i]) matches Part::Text(t) ==> t@.len() > 0) by {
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
            r.0 == self.shape_is(),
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

    /// Whether how letter case is ignored can change what it matches. A folding turns no other
    /// character into one of ASCII that is not a letter, so a text of those alone is found alike
    /// under each; it may change how many characters there are, which a `?` counts.
    #[verus_spec(r =>
        ensures
            r == exists|i: int| 0 <= i < self.syms().len() && cased(#[trigger] self.syms()[i]),
    )]
    pub(super) fn has_case(&self) -> bool {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.0@.len(),
                forall|i: int| 0 <= i < syms(self.0@.take(n as int)).len() ==> !cased(#[trigger] syms(self.0@.take(n as int))[i]),
            decreases self.0@.len() - n
        ))]
        while n < self.0.len() {
            proof_decl! { let ghost (less, more) = (syms(self.0@.take(n as int)), syms(self.0@.take(n + 1))); }
            proof! {
                let (all, k) = (self.0@, n as int);
                assert(all.take(k + 1) =~= all.take(k).push(all[k]));
                lemma_pushed(all.take(k), all[k]);
                lemma_within(all, k + 1);
            }
            let any = match &self.0[n] {
                Part::Any => false,
                Part::One => true,
                Part::Text(text) => letters(text),
            };
            if any {
                proof! {
                    let part = part_syms(self.0@[n as int]);
                    if self.0@[n as int] is One {
                        assert(cased(part[0]));
                    }
                    assert(more =~= less + part);
                    let i = choose|i: int| 0 <= i < part.len() && cased(#[trigger] part[i]);
                    assert(part[i] == more[less.len() + i]);
                    assert(self.syms()[less.len() + i] == more[less.len() + i]);
                }
                return true;
            }
            proof! {
                assert forall|i: int| 0 <= i < more.len() implies !cased(#[trigger] more[i]) by {
                    if i < less.len() {
                        assert(more[i] == less[i]);
                    } else {
                        assert(more[i] == part_syms(self.0@[n as int])[i - less.len()]);
                    }
                }
            }
            n += 1;
        }
        proof! { assert(self.0@.take(n as int) =~= self.0@); }
        false
    }

    /// Every dash `windash` knows, written `-`.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.wf(),
            r.syms() == dashed(self.syms()),
    )]
    pub(super) fn one_dash(&self) -> Self {
        let mut of = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                n <= self.0@.len(),
                of@.len() == n,
                forall|i: int| 0 <= i < n ==> is_dashed(self.0@[i], #[trigger] of@[i]),
            decreases self.0@.len() - n
        ))]
        while n < self.0.len() {
            of.push(match &self.0[n] {
                Part::Any => Part::Any,
                Part::One => Part::One,
                Part::Text(text) => Part::Text(one_dash(text)),
            });
            proof! {
                assert(dashed(seq![Sym::Any]) =~= seq![Sym::Any]);
                assert(dashed(seq![Sym::One]) =~= seq![Sym::One]);
            }
            n += 1;
        }
        proof! { lemma_dashed(self.0@, of@); }
        Self(of)
    }

    /// The text with a NUL beside each character, as a UTF-16 text of ASCII is when its bytes are
    /// read one by one. `None` for any other text.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is Some == of_ascii(self.syms()),
            r matches Some(of) ==> of.wf() && of.syms() == wide(self.syms(), high_first),
    )]
    pub(super) fn wide(&self, high_first: bool) -> Option<Self> {
        let mut of = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                n <= self.0@.len(),
                of@.len() == n,
                forall|i: int| 0 <= i < n ==> is_wide(self.0@[i], #[trigger] of@[i], high_first),
            decreases self.0@.len() - n
        ))]
        while n < self.0.len() {
            of.push(match &self.0[n] {
                Part::Any => Part::Any,
                Part::One => Part::One,
                Part::Text(text) => match beside_nuls(text, high_first) {
                    Some(text) => Part::Text(text),
                    None => {
                        proof! { lemma_not_ascii(self.0@, n as int); }
                        return None;
                    }
                },
            });
            proof! {
                lemma_wide_one(Sym::Any, high_first);
                lemma_wide_one(Sym::One, high_first);
            }
            n += 1;
        }
        proof! { lemma_wide(self.0@, of@, high_first); }
        Some(Self(of))
    }
}

verus! {

/// The value begins with that of its first parts.
proof fn lemma_within(of: Seq<Part>, n: int)
    requires
        0 <= n <= of.len(),
    ensures
        syms(of.take(n)).len() <= syms(of).len(),
        syms(of).take(syms(of.take(n)).len() as int) == syms(of.take(n)),
        forall|i: int|
            0 <= i < syms(of.take(n)).len() ==> #[trigger] syms(of)[i] == syms(of.take(n))[i],
    decreases of.len() - n,
{
    if n == of.len() {
        assert(of.take(n) =~= of);
        assert(syms(of).take(syms(of).len() as int) =~= syms(of));
    } else {
        lemma_within(of, n + 1);
        assert(of.take(n + 1).drop_last() =~= of.take(n));
        let (a, b) = (syms(of.take(n)), syms(of.take(n + 1)));
        assert(b.take(a.len() as int) =~= a);
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] syms(of)[i] == a[i] by {
            assert(syms(of)[i] == b[i]);
        }
        assert(syms(of).take(a.len() as int) =~= a);
    }
}

/// Whether a part is another with every dash as one.
spec fn is_dashed(of: Part, made: Part) -> bool {
    &&& made is Text <==> of is Text
    &&& text_of(of).len() > 0 ==> text_of(made).len() > 0
    &&& part_syms(made) == dashed(part_syms(of))
}

/// Parts whose dashes are one are a value whose dashes are.
proof fn lemma_dashed(of: Seq<Part>, made: Seq<Part>)
    requires
        tidy(of),
        of.len() == made.len(),
        forall|i: int| 0 <= i < of.len() ==> is_dashed(of[i], #[trigger] made[i]),
    ensures
        tidy(made),
        syms(made) == dashed(syms(of)),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(syms(made) =~= dashed(syms(of)));
    } else {
        lemma_tidy(of);
        lemma_dashed(of.drop_last(), made.drop_last());
        assert(is_dashed(of.last(), made[made.len() - 1]));
        assert(syms(made) =~= dashed(syms(of)));
    }
    assert(tidy(made)) by {
        assert forall|i: int| 0 <= i < made.len() implies ((#[trigger] made[i]) matches Part::Text(
            t,
        ) ==> t@.len() > 0) by {
            assert(of[i] matches Part::Text(t) ==> t@.len() > 0);
            assert(text_of(made[i]).len() > 0 || !(made[i] is Text));
        }
        assert forall|i: int| 0 < i < made.len() implies !((#[trigger] made[i]) is Text && made[i
            - 1] is Text) by {
            assert(is_dashed(of[i], made[i]) && is_dashed(of[i - 1], made[i - 1]));
        }
    }
}

/// Parts without the last are as they should be too.
proof fn lemma_tidy(of: Seq<Part>)
    requires
        of.len() > 0,
        tidy(of),
    ensures
        tidy(of.drop_last()),
{
    let less = of.drop_last();
    assert forall|i: int| 0 <= i < less.len() implies ((#[trigger] less[i]) matches Part::Text(t)
        ==> t@.len() > 0) by {
        assert(less[i] == of[i]);
    }
    assert forall|i: int| 0 < i < less.len() implies !((#[trigger] less[i]) is Text && less[i
        - 1] is Text) by {
        assert(less[i] == of[i] && less[i - 1] == of[i - 1]);
    }
}

/// Whether a part is another of ASCII, with a NUL beside each character.
spec fn is_wide(of: Part, made: Part, high_first: bool) -> bool {
    &&& made is Text <==> of is Text
    &&& text_of(of).len() > 0 ==> text_of(made).len() > 0
    &&& of_ascii(part_syms(of))
    &&& part_syms(made) == wide(part_syms(of), high_first)
}

/// A wildcard has nothing beside it.
proof fn lemma_wide_one(of: Sym, high_first: bool)
    ensures
        !(of is Is) ==> wide(seq![of], high_first) == seq![of],
{
    assert(seq![of].drop_last() =~= Seq::empty());
    reveal_with_fuel(wide, 2);
    assert(!(of is Is) ==> wide(seq![of], high_first) =~= seq![of]);
}

/// Parts that are wide are a value that is.
proof fn lemma_wide(of: Seq<Part>, made: Seq<Part>, high_first: bool)
    requires
        tidy(of),
        of.len() == made.len(),
        forall|i: int| 0 <= i < of.len() ==> is_wide(of[i], #[trigger] made[i], high_first),
    ensures
        tidy(made),
        of_ascii(syms(of)),
        syms(made) == wide(syms(of), high_first),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_tidy(of);
        lemma_wide(of.drop_last(), made.drop_last(), high_first);
        let (less, part) = (syms(of.drop_last()), part_syms(of.last()));
        assert(is_wide(of.last(), made[made.len() - 1], high_first));
        lemma_wide_joined(less, part, high_first);
        assert forall|i: int| 0 <= i < syms(of).len() implies ((#[trigger] syms(
            of,
        )[i]) matches Sym::Is(c) ==> (c as u32) < 128) by {
            if i < less.len() {
                assert(syms(of)[i] == less[i]);
            } else {
                assert(syms(of)[i] == part[i - less.len()]);
            }
        }
    }
    assert(tidy(made)) by {
        assert forall|i: int| 0 <= i < made.len() implies ((#[trigger] made[i]) matches Part::Text(
            t,
        ) ==> t@.len() > 0) by {
            assert(of[i] matches Part::Text(t) ==> t@.len() > 0);
            assert(text_of(made[i]).len() > 0 || !(made[i] is Text));
        }
        assert forall|i: int| 0 < i < made.len() implies !((#[trigger] made[i]) is Text && made[i
            - 1] is Text) by {
            assert(is_wide(of[i], made[i], high_first) && is_wide(
                of[i - 1],
                made[i - 1],
                high_first,
            ));
        }
    }
}

/// A part that is not of ASCII makes the value none.
proof fn lemma_not_ascii(of: Seq<Part>, n: int)
    requires
        0 <= n < of.len(),
        !of_ascii(part_syms(of[n])),
    ensures
        !of_ascii(syms(of)),
{
    let part = part_syms(of[n]);
    let i = choose|i: int|
        0 <= i < part.len() && !((#[trigger] part[i]) matches Sym::Is(c) ==> (c as u32) < 128);
    assert(of.take(n + 1).drop_last() =~= of.take(n));
    lemma_within(of, n + 1);
    let at = syms(of.take(n)).len() + i;
    assert(syms(of.take(n + 1))[at] == part[i]);
    assert(syms(of)[at] == part[i]);
}

/// Two values in a row are wide one by one.
proof fn lemma_wide_joined(a: Seq<Sym>, b: Seq<Sym>, high_first: bool)
    ensures
        wide(a + b, high_first) == wide(a, high_first) + wide(b, high_first),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(wide(a, high_first) + wide(b, high_first) =~= wide(a, high_first));
    } else {
        lemma_wide_joined(a, b.drop_last(), high_first);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(wide(a + b, high_first) =~= wide(a, high_first) + wide(b, high_first));
    }
}

} // verus!

/// Whether a text has a letter, or a character that is not of ASCII.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < itself(text@).len() && cased(#[trigger] itself(text@)[i]),
)]
fn letters(text: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            forall|i: int| 0 <= i < iter.index() ==> !cased(#[trigger] itself(text@)[i]),
    ))]
    for c in text.chars() {
        if c.is_ascii_alphabetic() || !c.is_ascii() {
            proof! { assert(cased(itself(text@)[iter.index() as int])); }
            return true;
        }
        proof! { assert(!cased(itself(text@)[iter.index() as int])); }
    }
    false
}

/// Whether a character is a dash that `windash` knows.
#[verus_spec(r =>
    ensures
        r == is_dash(c),
)]
fn dash(c: char) -> bool {
    matches!(c, '-' | '/' | '\u{2013}' | '\u{2014}' | '\u{2015}')
}

/// A text with every dash of `windash` as `-`.
#[verus_spec(r =>
    ensures
        r@.len() == text@.len(),
        itself(r@) == dashed(itself(text@)),
)]
fn one_dash(text: &str) -> String {
    let mut out = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < iter.index() ==> Sym::Is(#[trigger] out@[i]) == dashed(itself(text@))[i],
    ))]
    for c in text.chars() {
        proof! { assert(itself(text@)[iter.index() as int] == Sym::Is(c)); }
        out.push(if dash(c) { '-' } else { c });
    }
    proof! { assert(itself(out@) =~= dashed(itself(text@))); }
    out
}

/// A text of ASCII with a NUL beside each character.
#[verus_spec(r =>
    ensures
        r is Some == of_ascii(itself(text@)),
        r matches Some(of) ==> itself(of@) == wide(itself(text@), high_first) && of@.len() >= text@.len(),
)]
fn beside_nuls(text: &str, high_first: bool) -> Option<String> {
    let mut out = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@.len() >= iter.index(),
            forall|i: int| 0 <= i < iter.index() ==> (#[trigger] text@[i] as u32) < 128,
            itself(out@) =~= wide(itself(text@.take(iter.index() as int)), high_first),
    ))]
    for c in text.chars() {
        proof! {
            let k = iter.index() as int;
            let more = itself(text@.take(k + 1));
            assert(more.drop_last() =~= itself(text@.take(k)));
            assert(more.last() == Sym::Is(c));
        }
        if !c.is_ascii() {
            proof! { assert(itself(text@)[iter.index() as int] == Sym::Is(c)); }
            return None;
        }
        if high_first {
            out.push('\0');
            out.push(c);
        } else {
            out.push(c);
            out.push('\0');
        }
    }
    proof! {
        assert(text@.take(text@.len() as int) =~= text@);
        assert forall|i: int| 0 <= i < itself(text@).len() implies ((#[trigger] itself(text@)[i]) matches Sym::Is(c) ==> (c as u32) < 128) by {
            assert((text@[i] as u32) < 128);
        }
    }
    Some(out)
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

/// A character of a value, or a wildcard.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    /// This character.
    Is(char),
    /// `*`.
    Any,
    /// `?`.
    One,
}

verus! {

/// What a step is.
spec fn step_sym(of: Step) -> Sym {
    match of {
        Step::Is(c) => Sym::Is(c),
        Step::Any => Sym::Any,
        Step::One => Sym::One,
    }
}

/// What some steps are.
spec fn step_syms(of: Seq<Step>) -> Seq<Sym> {
    of.map_values(|one: Step| step_sym(one))
}

/// The values some patterns are.
pub(super) open spec fn all_syms(of: Seq<Pattern>) -> Seq<Seq<Sym>> {
    of.map_values(|one: Pattern| one.syms())
}

/// Whether no name of a placeholder goes on past a character.
spec fn ends_name(of: Sym) -> bool {
    of matches Sym::Is(c) && (c == '%' || escapable(c))
}

/// Whether a value is another as far as `n`.
spec fn so_far(of: Seq<Sym>, every: bool, made: Seq<Sym>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> allowed(of, every, i, #[trigger] made[i])
}

/// Whether this can stand in the place of a character.
spec fn allowed(of: Seq<Sym>, every: bool, i: int, one: Sym) -> bool {
    if replaces(of, every, i) {
        one matches Sym::Is(c) && is_dash(c)
    } else {
        one == of[i]
    }
}

/// Whether one of some patterns is a value.
spec fn held(made: Seq<Pattern>, m: Seq<Sym>) -> bool {
    exists|k: int| 0 <= k < made.len() && (#[trigger] made[k]).syms() == m
}

/// Whether a value is one of some with one of these behind it.
spec fn made_of(before: Seq<Pattern>, ones: Seq<Sym>, m: Seq<Sym>) -> bool {
    m.len() > 0 && held(before, m.drop_last()) && ones.contains(m.last())
}

/// Whether some values are each way to write the first `n` characters of another.
spec fn begun(of: Seq<Sym>, every: bool, n: int, made: Seq<Pattern>) -> bool {
    &&& forall|k: int| 0 <= k < made.len() ==> (#[trigger] made[k]).wf()
    &&& forall|m: Seq<Sym>| #[trigger] held(made, m) <==> m.len() == n && so_far(of, every, m, n)
}

/// Whether some values are those before, each with one of these behind it.
spec fn followed(before: Seq<Pattern>, ones: Seq<Sym>, made: Seq<Pattern>) -> bool {
    &&& forall|k: int| 0 <= k < made.len() ==> (#[trigger] made[k]).wf()
    &&& forall|m: Seq<Sym>| #[trigger] held(made, m) <==> made_of(before, ones, m)
}

/// The dashes, in the order they are tried.
spec fn dashes() -> Seq<Sym> {
    seq![Sym::Is('-'), Sym::Is('/'), Sym::Is('\u{2013}'), Sym::Is('\u{2014}'), Sym::Is('\u{2015}')]
}

/// One character more, in each way it can be written.
proof fn lemma_followed(
    of: Seq<Sym>,
    every: bool,
    n: int,
    before: Seq<Pattern>,
    ones: Seq<Sym>,
    made: Seq<Pattern>,
)
    requires
        0 <= n < of.len(),
        begun(of, every, n, before),
        followed(before, ones, made),
        forall|one: Sym| allowed(of, every, n, one) <==> #[trigger] ones.contains(one),
    ensures
        begun(of, every, n + 1, made),
{
    assert forall|m: Seq<Sym>| #[trigger]
        held(made, m) <==> m.len() == n + 1 && so_far(of, every, m, n + 1) by {
        if m.len() == n + 1 {
            let less = m.drop_last();
            assert(m[n] == m.last());
            assert(so_far(of, every, m, n + 1) == (so_far(of, every, less, n) && allowed(
                of,
                every,
                n,
                m[n],
            ))) by {
                assert forall|i: int| 0 <= i < n implies #[trigger] less[i] == m[i] by {}
                if so_far(of, every, less, n) && allowed(of, every, n, m[n]) {
                    assert forall|i: int| 0 <= i < n + 1 implies allowed(
                        of,
                        every,
                        i,
                        #[trigger] m[i],
                    ) by {
                        if i < n {
                            assert(less[i] == m[i]);
                        }
                    }
                }
            }
            assert(held(before, less) == so_far(of, every, less, n));
        } else if m.len() > 0 {
            assert(!held(before, m.drop_last()));
        }
    }
}

/// All of the characters written are the values `windash` makes.
proof fn lemma_begun(of: Seq<Sym>, every: bool, made: Seq<Pattern>)
    requires
        begun(of, every, of.len() as int, made),
    ensures
        forall|m: Seq<Sym>| #[trigger] all_syms(made).contains(m) <==> permuted(of, every, m),
{
    assert forall|m: Seq<Sym>| #[trigger]
        all_syms(made).contains(m) <==> permuted(of, every, m) by {
        if all_syms(made).contains(m) {
            let k = choose|k: int| 0 <= k < all_syms(made).len() && all_syms(made)[k] == m;
            assert(made[k].syms() == m);
            assert(held(made, m));
            assert forall|i: int| 0 <= i < of.len() implies if replaces(of, every, i) {
                (#[trigger] m[i]) matches Sym::Is(c) && is_dash(c)
            } else {
                m[i] == of[i]
            } by {
                assert(allowed(of, every, i, m[i]));
            }
        }
        if permuted(of, every, m) {
            assert(so_far(of, every, m, of.len() as int)) by {
                assert forall|i: int| 0 <= i < of.len() implies allowed(
                    of,
                    every,
                    i,
                    #[trigger] m[i],
                ) by {}
            }
            assert(held(made, m));
            let k = choose|k: int| 0 <= k < made.len() && (#[trigger] made[k]).syms() == m;
            assert(all_syms(made)[k] == m);
        }
    }
}

/// More characters have as many dashes, or more.
proof fn lemma_replaced(of: Seq<Sym>, every: bool, n: nat, m: nat)
    requires
        n <= m,
    ensures
        replaced(of, every, n) <= replaced(of, every, m) <= replaced(of, every, n) + (m - n),
    decreases m - n,
{
    if n < m {
        lemma_replaced(of, every, n, (m - 1) as nat);
    }
}

} // verus!

#[verus_verify]
impl Pattern {
    /// Its characters and wildcards, one by one.
    #[verus_spec(r =>
        ensures
            step_syms(r@) == self.syms(),
    )]
    fn steps(&self) -> Vec<Step> {
        let mut out = Vec::new();
        let mut n = 0;
        proof! { assert(step_syms(out@) =~= syms(self.0@.take(0))); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.0@.len(),
                step_syms(out@) == syms(self.0@.take(n as int)),
            decreases self.0@.len() - n
        ))]
        while n < self.0.len() {
            proof_decl! { let ghost was = out@; }
            proof! {
                let (all, k) = (self.0@, n as int);
                assert(all.take(k + 1) =~= all.take(k).push(all[k]));
                lemma_pushed(all.take(k), all[k]);
            }
            match &self.0[n] {
                Part::Any => out.push(Step::Any),
                Part::One => out.push(Step::One),
                Part::Text(text) =>
                {
                    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                        invariant
                            iter.seq() == text@,
                            out@.len() == was.len() + iter.index(),
                            out@.take(was.len() as int) =~= was,
                            forall|i: int| 0 <= i < iter.index() ==> #[trigger] out@[was.len() + i] == Step::Is(text@[i]),
                    ))]
                    for c in text.chars() {
                        out.push(Step::Is(c));
                    }
                }
            }
            proof! {
                assert(step_syms(out@) =~= step_syms(was) + part_syms(self.0@[n as int])) by {
                    assert forall|i: int| 0 <= i < was.len() implies out@[i] == #[trigger] was[i] by {
                        assert(out@.take(was.len() as int)[i] == was[i]);
                    }
                    assert forall|i: int| was.len() <= i < out@.len() implies step_sym(#[trigger] out@[i]) == part_syms(self.0@[n as int])[i - was.len()] by {
                        let j = i - was.len();
                        assert(out@[was.len() + j] == out@[i]);
                    }
                }
            }
            n += 1;
        }
        proof! { assert(self.0@.take(n as int) =~= self.0@); }
        out
    }

    /// Whether it has a `%name%`.
    #[verus_spec(r =>
        ensures
            r == has_placeholder(self.syms()),
    )]
    pub(super) fn has_placeholder(&self) -> bool {
        let steps = self.steps();
        proof_decl! { let ghost of = self.syms(); }
        // The last `%` that a name may follow.
        let mut last: Option<usize> = None;
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= steps@.len(),
                of == self.syms(),
                of == step_syms(steps@),
                forall|i: int, j: int| j < n ==> !#[trigger] is_placeholder(of, i, j),
                last matches Some(i) ==> i < n && of[i as int] == Sym::Is('%'),
                forall|k: int| 0 <= k < n && (last matches Some(i) ==> i < k) ==> #[trigger] of[k] != Sym::Is('%') || last is None && exists|m: int| k < m < n && ends_name(#[trigger] of[m]),
                last matches Some(i) ==> forall|k: int| i < k < n ==> !ends_name(#[trigger] of[k]),
            decreases steps@.len() - n
        ))]
        while n < steps.len() {
            proof! { assert(of[n as int] == step_sym(steps@[n as int])); }
            match steps[n] {
                Step::Is('%') => {
                    match last {
                        Some(i) if i + 1 < n => {
                            proof! {
                                assert forall|k: int| i < k < n implies !((#[trigger] of[k]) matches Sym::Is(c) && (c == '%' || escapable(c))) by {
                                    assert(!ends_name(of[k]));
                                }
                                assert(is_placeholder(of, i as int, n as int));
                            }
                            return true;
                        }
                        _ => {}
                    }
                    proof! {
                        assert forall|i: int| !#[trigger] is_placeholder(of, i, n as int) by {
                            if is_placeholder(of, i, n as int) {
                                assert(of[i] == Sym::Is('%'));
                                if last is None {
                                    let m = choose|m: int| i < m < n && ends_name(#[trigger] of[m]);
                                    assert(ends_name(of[m]));
                                } else if i < last->0 {
                                    assert(of[last->0 as int] == Sym::Is('%'));
                                }
                            }
                        }
                    }
                    last = Some(n);
                }
                Step::Is('*' | '?' | '\\') => {
                    proof! {
                        assert(ends_name(of[n as int]));
                        assert forall|i: int| !#[trigger] is_placeholder(of, i, n as int) by {}
                    }
                    last = None;
                }
                _ => {
                    proof! {
                        assert forall|i: int| !#[trigger] is_placeholder(of, i, n as int) by {}
                    }
                }
            }
            n += 1;
        }
        proof! {
            assert(of.len() == steps@.len());
        }
        false
    }

    /// The same again, with one step behind it.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.wf(),
            r.syms() == self.syms().push(step_sym(one)),
    )]
    fn and(&self, one: Step) -> Self {
        let mut of = self.again();
        match one {
            Step::Is(c) => of.push(c),
            Step::Any => of.one_more(Part::Any),
            Step::One => of.one_more(Part::One),
        }
        proof! { assert(of.syms() =~= self.syms().push(step_sym(one))); }
        of
    }

    /// The values `windash` makes of it: a `-` or `/` that starts a word, and has no word before
    /// it, as each of the five, as pySigma does. With `every`, as the specification has it: every
    /// dash as each of them. `None` past three of them, which pySigma refuses.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is None == (replaced(self.syms(), every, self.syms().len()) > 3),
            r matches Some(all) ==> {
                &&& forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).wf()
                &&& forall|m: Seq<Sym>| #[trigger] all_syms(all@).contains(m) <==> permuted(self.syms(), every, m)
            },
    )]
    pub(super) fn windash(&self, every: bool) -> Option<Vec<Self>> {
        let steps = self.steps();
        let mut made = vec![Self(Vec::new())];
        let mut found = 0;
        let mut n = 0;
        proof_decl! { let ghost of = self.syms(); }
        proof! {
            assert(made@[0].syms() =~= Seq::empty());
            assert forall|m: Seq<Sym>| #[trigger] held(made@, m) <==> m.len() == 0 && so_far(of, every, m, 0) by {
                if m.len() == 0 {
                    assert(m =~= Seq::empty());
                    assert(made@[0].syms() == m);
                }
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= steps@.len(),
                of == self.syms(),
                of == step_syms(steps@),
                found == replaced(of, every, n as nat),
                found <= 3,
                begun(of, every, n as int, made@),
            decreases steps@.len() - n
        ))]
        while n < steps.len() {
            let ones = if replaced_at(&steps, every, n) {
                found += 1;
                if found > MOST_DASHES {
                    proof! { lemma_replaced(of, every, (n + 1) as nat, of.len()); }
                    return None;
                }
                vec![
                    Step::Is('-'),
                    Step::Is('/'),
                    Step::Is('\u{2013}'),
                    Step::Is('\u{2014}'),
                    Step::Is('\u{2015}'),
                ]
            } else {
                vec![steps[n]]
            };
            let more = times(&made, &ones);
            proof! {
                let all = step_syms(ones@);
                assert(of[n as int] == step_sym(steps@[n as int]));
                assert forall|one: Sym| allowed(of, every, n as int, one) <==> #[trigger] all.contains(one) by {
                    if replaces(of, every, n as int) {
                        assert(all =~= dashes());
                        assert(all[0] == Sym::Is('-') && all[1] == Sym::Is('/') && all[2] == Sym::Is('\u{2013}')
                            && all[3] == Sym::Is('\u{2014}') && all[4] == Sym::Is('\u{2015}'));
                    } else {
                        assert(all[0] == of[n as int]);
                    }
                }
                lemma_followed(of, every, n as int, made@, all, more@);
            }
            made = more;
            n += 1;
        }
        proof! { lemma_begun(of, every, made@); }
        Some(made)
    }

    /// Whether pySigma replaces every dash of it.
    #[verus_spec(r =>
        ensures
            r == meaning::same_dashes(self.syms()),
    )]
    pub(super) fn same_dashes(&self) -> bool {
        let steps = self.steps();
        let mut n = 0;
        proof_decl! { let ghost of = self.syms(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= steps@.len(),
                of == self.syms(),
                of == step_syms(steps@),
                forall|i: int| 0 <= i < n ==> replaces(of, false, i) == #[trigger] replaces(of, true, i),
            decreases steps@.len() - n
        ))]
        while n < steps.len() {
            if replaced_at(&steps, false, n) != replaced_at(&steps, true, n) {
                return false;
            }
            n += 1;
        }
        true
    }
}

/// Each of some values with each of some steps behind it.
#[verus_spec(r =>
    requires
        forall|k: int| 0 <= k < before@.len() ==> (#[trigger] before@[k]).wf(),
    ensures
        followed(before@, step_syms(ones@), r@),
)]
fn times(before: &[Pattern], ones: &[Step]) -> Vec<Pattern> {
    let mut made = Vec::new();
    let mut a = 0;
    proof_decl! { let ghost all = step_syms(ones@); }
    proof! {
        assert forall|m: Seq<Sym>| #[trigger] held(made@, m) <==> made_of(before@.take(0), all, m) by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= before@.len(),
            all == step_syms(ones@),
            forall|k: int| 0 <= k < before@.len() ==> (#[trigger] before@[k]).wf(),
            followed(before@.take(a as int), all, made@),
        decreases before@.len() - a
    ))]
    while a < before.len() {
        let mut b = 0;
        proof_decl! { let ghost was = made@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a < before@.len(),
                b <= ones@.len(),
                all == step_syms(ones@),
                forall|k: int| 0 <= k < before@.len() ==> (#[trigger] before@[k]).wf(),
                made@.len() == was.len() + b,
                forall|k: int| 0 <= k < was.len() ==> #[trigger] made@[k] == was[k],
                forall|j: int| 0 <= j < b ==> (#[trigger] made@[was.len() + j]).wf() && made@[was.len() + j].syms() == before@[a as int].syms().push(all[j]),
            decreases ones@.len() - b
        ))]
        while b < ones.len() {
            proof! { assert(all[b as int] == step_sym(ones@[b as int])); }
            made.push(before[a].and(ones[b]));
            b += 1;
        }
        proof! { lemma_times(before@, a as int, all, was, made@); }
        a += 1;
    }
    proof! { assert(before@.take(a as int) =~= before@); }
    made
}

verus! {

/// One value more, with each of some steps behind it.
proof fn lemma_times(
    before: Seq<Pattern>,
    a: int,
    ones: Seq<Sym>,
    was: Seq<Pattern>,
    made: Seq<Pattern>,
)
    requires
        0 <= a < before.len(),
        followed(before.take(a), ones, was),
        made.len() == was.len() + ones.len(),
        forall|k: int| 0 <= k < was.len() ==> #[trigger] made[k] == was[k],
        forall|j: int|
            0 <= j < ones.len() ==> (#[trigger] made[was.len() + j]).wf() && made[was.len()
                + j].syms() == before[a].syms().push(ones[j]),
    ensures
        followed(before.take(a + 1), ones, made),
{
    let (less, more) = (before.take(a), before.take(a + 1));
    assert forall|k: int| 0 <= k < made.len() implies (#[trigger] made[k]).wf() by {
        if k < was.len() {
            assert(was[k].wf());
        } else {
            assert(made[was.len() + (k - was.len())].wf());
        }
    }
    assert forall|m: Seq<Sym>| #[trigger] held(made, m) <==> made_of(more, ones, m) by {
        if held(made, m) {
            let k = choose|k: int| 0 <= k < made.len() && (#[trigger] made[k]).syms() == m;
            if k < was.len() {
                assert(was[k].syms() == m);
                assert(held(was, m));
                lemma_has_more(before, a, m.drop_last());
            } else {
                let j = k - was.len();
                assert(made[was.len() + j].syms() == before[a].syms().push(ones[j]));
                assert(m.drop_last() =~= before[a].syms());
                assert(more[a].syms() == m.drop_last());
            }
        }
        if made_of(more, ones, m) {
            lemma_has_more(before, a, m.drop_last());
            if held(less, m.drop_last()) {
                assert(held(was, m));
                let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k]).syms() == m;
                assert(made[k].syms() == m);
            } else {
                let j = choose|j: int| 0 <= j < ones.len() && ones[j] == m.last();
                assert(made[was.len() + j].syms() == before[a].syms().push(ones[j]));
                assert(m.drop_last().push(m.last()) =~= m);
            }
        }
    }
}

/// One of some values more is one of them, or that one.
proof fn lemma_has_more(of: Seq<Pattern>, a: int, m: Seq<Sym>)
    requires
        0 <= a < of.len(),
    ensures
        held(of.take(a + 1), m) == (held(of.take(a), m) || of[a].syms() == m),
{
    let (less, more) = (of.take(a), of.take(a + 1));
    if held(more, m) {
        let k = choose|k: int| 0 <= k < more.len() && (#[trigger] more[k]).syms() == m;
        if k < a {
            assert(less[k].syms() == m);
        }
    }
    if held(less, m) {
        let k = choose|k: int| 0 <= k < less.len() && (#[trigger] less[k]).syms() == m;
        assert(more[k].syms() == m);
    }
    assert(more[a] == of[a]);
}

} // verus!

/// Whether `windash` replaces the character at a place.
#[verus_spec(r =>
    requires
        at < of@.len(),
    ensures
        r == replaces(step_syms(of@), every, at as int),
)]
fn replaced_at(of: &[Step], every: bool, at: usize) -> bool {
    let Step::Is(c) = of[at] else {
        return false;
    };
    if every && dash(c) {
        return true;
    }
    (c == '-' || c == '/')
        && (at == 0 || !is_word(of[at - 1]))
        && at + 1 < of.len()
        && is_word(of[at + 1])
}

/// Whether a step is a character of a word.
#[verus_spec(r =>
    ensures
        r == of_word(step_sym(of)),
)]
fn is_word(of: Step) -> bool {
    match of {
        Step::Is(c) => is_letter_or_digit(c) || c == '_',
        Step::Any | Step::One => false,
    }
}

/// Whether Unicode has a character as a letter or a number.
#[verus_spec(r =>
    ensures
        r == letter_or_digit(c),
)]
fn is_letter_or_digit(c: char) -> bool {
    let (kind, _) = opentide_mir::category(c);
    kind == 'L' || kind == 'N'
}

/// How the bytes of a text are made before Base64 encodes them.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Encoding {
    /// `utf16le`, `wide`.
    LittleEndian,
    /// `utf16be`.
    BigEndian,
    /// `utf16`: little endian after a byte order mark.
    Marked,
}

verus! {

/// What an encoding is.
pub(super) open spec fn encoded_as(of: Option<Encoding>) -> Bytes {
    match of {
        None => Bytes::Plain,
        Some(Encoding::LittleEndian) => Bytes::Wide(false),
        Some(Encoding::BigEndian) => Bytes::Wide(true),
        Some(Encoding::Marked) => Bytes::Marked,
    }
}

} // verus!

/// The bytes of a text.
#[verus_spec(r =>
    ensures
        r@ == bytes_of(text@, encoded_as(encoding)),
)]
pub(super) fn bytes(text: &str, encoding: Option<Encoding>) -> Vec<u8> {
    let high_first = match encoding {
        None => {
            let mut plain = Vec::new();
            plain.extend_from_slice(text.as_bytes());
            proof! { assert(plain@ =~= bytes_of(text@, Bytes::Plain)); }
            return plain;
        }
        Some(Encoding::BigEndian) => true,
        Some(Encoding::LittleEndian | Encoding::Marked) => false,
    };
    let mut out = Vec::new();
    if matches!(encoding, Some(Encoding::Marked)) {
        out.push(0xFF);
        out.push(0xFE);
    }
    proof_decl! { let ghost was = out@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@ =~= was + wide_bytes(text@.take(iter.index() as int), high_first),
    ))]
    for c in text.chars() {
        proof! {
            let k = iter.index() as int;
            assert(text@.take(k + 1).drop_last() =~= text@.take(k));
        }
        let n = c as u32;
        if n < 0x10000 {
            unit(&mut out, n, high_first);
        } else {
            unit(&mut out, 0xD800 + (n - 0x10000) / 1024, high_first);
            unit(&mut out, 0xDC00 + (n - 0x10000) % 1024, high_first);
        }
    }
    proof! {
        assert(text@.take(text@.len() as int) =~= text@);
        assert(encoding is Some && !(encoding == Some(Encoding::Marked)) ==> was =~= Seq::empty());
        assert(out@ =~= bytes_of(text@, encoded_as(encoding)));
    }
    out
}

/// Adds the two bytes of a unit of UTF-16.
#[verus_spec(
    requires
        unit < 0x10000,
    ensures
        final(out)@ == old(out)@ + unit_bytes(unit as int, high_first),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a half of 16 bits, as the proof holds"
)]
fn unit(out: &mut Vec<u8>, unit: u32, high_first: bool) {
    let (high, low) = ((unit / 256) as u8, (unit % 256) as u8);
    proof_decl! { let ghost was = out@; }
    if high_first {
        out.push(high);
        out.push(low);
    } else {
        out.push(low);
        out.push(high);
    }
    proof! { assert(out@ =~= was + unit_bytes(unit as int, high_first)); }
}

/// A digit of Base64.
#[verus_spec(r =>
    requires
        n < 64,
    ensures
        r == digit(n as int),
)]
fn as_digit(n: u8) -> char {
    if n < 26 {
        (b'A' + n) as char
    } else if n < 52 {
        (b'a' + (n - 26)) as char
    } else if n < 62 {
        (b'0' + (n - 52)) as char
    } else if n == 62 {
        '+'
    } else {
        '/'
    }
}

/// The digits of some bytes, without what fills the last group.
#[verus_spec(r =>
    ensures
        r@.len() == digits(of@.len() as int),
        forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] == digit(six(of@, k)),
)]
fn as_digits(of: &[u8]) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            at <= of@.len(),
            at % 3 == 0,
            out@.len() == at / 3 * 4,
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == digit(six(of@, k)),
        ensures
            out@.len() == digits(of@.len() as int),
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == digit(six(of@, k)),
        decreases of@.len() - at
    ))]
    while at < of.len() {
        let left = of.len() - at;
        let a = of[at];
        let b = if left > 1 { of[at + 1] } else { 0 };
        let c = if left > 2 { of[at + 2] } else { 0 };
        proof! {
            let g = at as int / 3;
            assert((g * 4) / 4 == g && (g * 4 + 1) / 4 == g && (g * 4 + 2) / 4 == g && (g * 4 + 3) / 4 == g);
            assert(a == byte(of@, g * 3) && b == byte(of@, g * 3 + 1) && c == byte(of@, g * 3 + 2));
        }
        out.push(as_digit(a / 4));
        out.push(as_digit(a % 4 * 16 + b / 16));
        if left > 1 {
            out.push(as_digit(b % 16 * 4 + c / 64));
        }
        if left < 3 {
            break;
        }
        out.push(as_digit(c % 64));
        at += 3;
    }
    out
}

/// Base64, padded.
#[verus_spec(r =>
    ensures
        r@ == meaning::base64(of@),
)]
pub(super) fn base64(of: &[u8]) -> String {
    let digits = as_digits(of);
    let mut out = some_of(&digits, 0, digits.len());
    let last = of.len() % 3;
    if last > 0 {
        out.push('=');
        if last == 1 {
            out.push('=');
        }
    }
    proof! { assert(out@ =~= meaning::base64(of@)); }
    out
}

/// Some characters as a text.
#[verus_spec(r =>
    requires
        to <= of@.len(),
    ensures
        r@ == (if from <= to { of@.subrange(from as int, to as int) } else { Seq::empty() }),
)]
fn some_of(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut n = from;
    proof! { assert(from <= to ==> of@.subrange(from as int, from as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= of@.len(),
            from <= n,
            from <= to ==> n <= to,
            from > to ==> n == from && out@ == Seq::<char>::empty(),
            from <= to ==> out@ == of@.subrange(from as int, n as int),
        decreases to - n
    ))]
    while n < to {
        out.push(of[n]);
        proof! { assert(out@ =~= of@.subrange(from as int, n + 1)); }
        n += 1;
    }
    out
}

/// What of a text's Base64 is the same whatever stands around the text, for each of the three
/// places it may start at in a group of three bytes.
#[verus_spec(r =>
    ensures
        forall|before: int| 0 <= before < 3 ==> (#[trigger] r@[before])@ == meaning::base64_offset(of@, before),
)]
pub(super) fn base64_offsets(of: &[u8]) -> [String; 3] {
    [offset(of, 0, 0), offset(of, 1, 2), offset(of, 2, 3)]
}

#[cfg(verus_keep_ghost)]
verus! {

/// The digits of a text behind some zeros, but for those that hold bits of what stands
/// around it, are what is the same at that place.
#[verifier::spinoff_prover]
proof fn lemma_offset(of: Seq<u8>, before: int, all: Seq<u8>, made: Seq<char>, out: Seq<char>)
    requires
        0 <= before < 3,
        all == Seq::new(before as nat, |i: int| 0u8) + of,
        made.len() == digits(all.len() as int),
        forall|k: int| 0 <= k < made.len() ==> #[trigger] made[k] == digit(six(all, k)),
        ({
            let from = digits(before);
            let to = if all.len() % 3 == 0 || made.len() == 0 {
                made.len() as int
            } else {
                made.len() - 1
            };
            out == if from <= to {
                made.subrange(from, to)
            } else {
                Seq::empty()
            }
        }),
    ensures
        out == meaning::base64_offset(of, before),
{
    assert(out =~= meaning::base64_offset(of, before));
}

} // verus!
/// The same for one of the places, from the first digit that is the text's own.
#[verus_spec(r =>
    requires
        before < 3,
        from == digits(before as int),
    ensures
        r@ == meaning::base64_offset(of@, before as int),
)]
fn offset(of: &[u8], before: usize, from: usize) -> String {
    let mut all = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= before,
            all@ == Seq::new(n as nat, |i: int| 0u8),
        decreases before - n
    ))]
    while n < before {
        all.push(0);
        proof! { assert(all@ =~= Seq::new((n + 1) as nat, |i: int| 0u8)); }
        n += 1;
    }
    all.extend_from_slice(of);
    let digits = as_digits(&all);
    // The last digit holds bits of what follows, unless the text fills its last group.
    let to = if all.len() % 3 == 0 || digits.is_empty() {
        digits.len()
    } else {
        digits.len() - 1
    };
    let out = some_of(&digits, from, to);
    proof! {
        assert(all@ =~= Seq::new(before as nat, |i: int| 0u8) + of@);
        lemma_offset(of@, before as int, all@, digits@, out@);
    }
    out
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

    /// As `\w` of pySigma's regular expressions has it, which is not what Unicode calls alphabetic: a vowel's sign is a
    /// mark.
    #[test]
    fn a_letter_or_a_number_is_one_of_any_script() {
        let yes = [
            'a', 'Z', '0', '9', // ASCII
            'é', 'ß', 'ª', 'µ', '²', '½', // Latin-1
            '٣', '३', '௰', 'Ⅻ', // numbers of other scripts
            '中', 'ا',
        ];
        for c in yes {
            assert!(is_letter_or_digit(c), "{c:?}");
        }
        let no = [
            '_', '-', '/', ' ', '\0', // ASCII
            '×', '÷', '·', '«', '©', '\u{a0}', '\u{ad}', // Latin-1
            '\u{300}', '\u{301}', '\u{94d}', '\u{345}', '\u{940}', // marks, some alphabetic
            '\u{2013}', '\u{2014}', '\u{2015}', '😀',
        ];
        for c in no {
            assert!(!is_letter_or_digit(c), "{c:?}");
        }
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
