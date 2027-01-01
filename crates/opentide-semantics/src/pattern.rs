//! Regular expressions, once read: a tree, where it can lead from a place, and
//! its successive matches (specs/mir.md, "Regular expressions").
//!
//! `perl.rs` and `lucene.rs` read a pattern's text into a tree.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::text::{ascii_lower, digits_value, leading};
#[cfg(verus_keep_ghost)]
use crate::unicode::{Property, category, has, simple_fold, unicode_space};
use crate::value::Text;
use crate::words::{Case, Dialect};

verus! {

/// A set of characters that has a name.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Named {
    /// Every character.
    Any,
    /// `0-9`.
    Digit,
    /// `0-9A-Za-z_`.
    Word,
    /// The same, U+017F and U+212A.
    WordFolded,
    /// U+0009, U+000A, U+000C, U+000D, U+0020.
    SpaceRe2,
    /// The same and U+000B.
    SpacePerl,
    /// U+0009, U+000A, U+000D, U+0020.
    SpaceLucene,
    /// `\h`.
    Horizontal,
    /// `\v` as a set.
    Vertical,
    /// The characters that end a line in Java.
    LineEnd,
    /// `[:alpha:]`.
    Alpha,
    /// `[:alnum:]`.
    Alnum,
    /// `[:upper:]`.
    Upper,
    /// `[:lower:]`.
    Lower,
    /// `[:blank:]`.
    Blank,
    /// `[:punct:]`.
    Punct,
    /// `[:xdigit:]`.
    Xdigit,
    /// `[:cntrl:]`.
    Cntrl,
    /// `[:graph:]`.
    Graph,
    /// `[:print:]`.
    Print,
    /// The category `Nd`.
    UnicodeDigit,
    /// White space.
    UnicodeSpace,
    /// A word character.
    UnicodeWord,
    /// The categories that start with a letter, or the one of two.
    Category(char, Option<char>),
}

/// What a part of a class is of.
#[derive(Clone, Copy)]
pub enum Chars {
    /// From one character to another.
    Range(char, char),
    /// A set with a name.
    Of(Named),
}

/// A part of a class.
#[derive(Clone, Copy)]
pub struct Part {
    /// Its characters.
    pub of: Chars,
    /// Whether it is every other one instead.
    pub negated: bool,
    /// Which letter case it takes for the same.
    pub case: Case,
}

/// What `\b` is an edge of.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Edge {
    /// `\w` of ASCII.
    Ascii,
    /// "And of the marks (`Mn`) behind a letter or a digit."
    Java,
    /// A word character.
    Unicode,
    /// "A word character that is no joiner."
    NoJoiner,
}

/// A place between two characters.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Place {
    /// "The start of the text."
    Start,
    /// "Its end."
    End,
    /// "The start, or behind a line end."
    AfterNewline,
    /// "The end, or before a line end."
    BeforeNewline,
    /// "The start, or behind a line end that does not end the text."
    LineStart,
    /// "The end, or before a line end that ends the text."
    LastNewline,
    /// "Before a line end, or the end when no line end stands before it."
    RubyLineEnd,
    /// `LineStart` with Java's line ends, "but never the end of the text".
    JavaLineStart,
    /// `BeforeNewline` with Java's line ends.
    JavaLineEnd,
    /// `LastNewline` with Java's line ends.
    LastLineEnd,
    /// An edge of a word, or with `false` a place that is none.
    Edge(Edge, bool),
}

/// Which of its outcomes a repetition prefers.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum How {
    /// "Prefers to go on."
    Greedy,
    /// "To stop."
    Lazy,
    /// Greedy, and keeps "its first outcome only".
    Possessive,
}

/// A pattern that was read.
pub ghost enum Tree {
    /// Nothing: an empty text.
    Empty,
    /// One character: of a class's parts, or with `true` of none of them.
    One(Seq<Part>, bool),
    /// A place.
    At(Place),
    /// What a group holds.
    Back(nat, Case),
    /// One behind the other.
    Row(Box<Tree>, Box<Tree>),
    /// Alternatives.
    Either(Box<Tree>, Box<Tree>),
    /// A group, with the number under which it captures.
    Group(Option<nat>, Box<Tree>),
    /// A repetition: of what, at least and at most how often, and whether an
    /// empty pass counts only as the first.
    Repeat(Box<Tree>, nat, Option<nat>, How, bool),
    /// `(?>…)`.
    Atomic(Box<Tree>),
    /// `(?=…)`, or with `true` `(?!…)`.
    Ahead(Box<Tree>, bool),
    /// `(?<=…)`, or with `true` `(?<!…)`, and its least and greatest width.
    Behind(Box<Tree>, bool, nat, nat),
    /// Lucene's `&`: "a text that both sides match".
    Both(Box<Tree>, Box<Tree>),
    /// Lucene's `~`: "a text that the one item behind it does not match".
    Not(Box<Tree>),
    /// Lucene's `<n-m>`, and how many digits it has, 0 for any.
    Number(nat, nat, nat),
}

/// "A **state** (a place in the text, and what each group holds)."
pub ghost struct State {
    /// The place.
    pub at: nat,
    /// Where the text of each group stands, that of group 1 first.
    pub groups: Seq<Option<(nat, nat)>>,
}

/// Which outcome is looked for.
pub ghost enum Want {
    /// Any.
    Any,
    /// One that ends here.
    EndsAt(nat),
    /// One that ends behind this place.
    Past(nat),
}

/// Whether two characters are "the same under `case`".
pub open spec fn alike(case: Case, a: char, b: char) -> bool {
    match case {
        Case::Ascii => ascii_lower(a) == ascii_lower(b),
        Case::Simple => simple_fold(a) == simple_fold(b),
        _ => a == b,
    }
}

/// "A **word character** has the property `Alphabetic`, a category that starts
/// with `M`, or the category `Nd` or `Pc`", without the joiners.
pub open spec fn word_character(c: char) -> bool {
    has(Property::Alphabetic, c) || category(c).0 == 'M' || category(c) == ('N', 'd') || category(c)
        == ('P', 'c')
}

/// Whether a named set has a character.
#[verifier::opaque_outside_module]
pub open spec fn among(of: Named, c: char) -> bool {
    let n = c as u32;
    let digit = '0' <= c <= '9';
    let upper = 'A' <= c <= 'Z';
    let lower = 'a' <= c <= 'z';
    let line_end = n == 0x0A || n == 0x0D || n == 0x85 || n == 0x2028 || n == 0x2029;
    match of {
        Named::Any => true,
        Named::Digit => digit,
        Named::Word => digit || upper || lower || c == '_',
        Named::WordFolded => digit || upper || lower || c == '_' || n == 0x17F || n == 0x212A,
        Named::SpaceRe2 => n == 0x09 || n == 0x0A || n == 0x0C || n == 0x0D || n == 0x20,
        Named::SpacePerl => 0x09 <= n <= 0x0D || n == 0x20,
        Named::SpaceLucene => n == 0x09 || n == 0x0A || n == 0x0D || n == 0x20,
        Named::Horizontal => n == 0x09 || n == 0x20 || n == 0xA0 || n == 0x1680 || n == 0x180E
            || 0x2000 <= n <= 0x200A || n == 0x202F || n == 0x205F || n == 0x3000,
        Named::Vertical => line_end || n == 0x0B || n == 0x0C,
        Named::LineEnd => line_end,
        Named::Alpha => upper || lower,
        Named::Alnum => digit || upper || lower,
        Named::Upper => upper,
        Named::Lower => lower,
        Named::Blank => n == 0x09 || n == 0x20,
        Named::Punct => '!' <= c <= '/' || ':' <= c <= '@' || '[' <= c <= '`' || '{' <= c <= '~',
        Named::Xdigit => digit || 'A' <= c <= 'F' || 'a' <= c <= 'f',
        Named::Cntrl => n <= 0x1F || n == 0x7F,
        Named::Graph => '!' <= c <= '~',
        Named::Print => ' ' <= c <= '~',
        Named::UnicodeDigit => category(c) == ('N', 'd'),
        Named::UnicodeSpace => unicode_space(c),
        Named::UnicodeWord => word_character(c) || n == 0x200C || n == 0x200D,
        Named::Category(first, second) => category(c).0 == first && (second is Some ==> category(
            c,
        ).1 == second->0),
    }
}

/// Whether a part's characters are these, before letter case.
pub open spec fn holds(of: Chars, c: char) -> bool {
    match of {
        Chars::Range(low, high) => low <= c <= high,
        Chars::Of(name) => among(name, c),
    }
}

/// "A character of the text is in a class […] when one that is the same under
/// `case` is."
pub open spec fn in_part(of: Part, c: char) -> bool {
    of.negated != exists|x: char| alike(of.case, c, x) && #[trigger] holds(of.of, x)
}

/// "The `^` of a class is applied last."
pub open spec fn takes(parts: Seq<Part>, negated: bool, c: char) -> bool {
    negated != exists|i: int| 0 <= i < parts.len() && in_part(#[trigger] parts[i], c)
}

/// The character at a place, where one stands.
pub open spec fn char_at(s: Text, i: int) -> Option<char> {
    if 0 <= i < s.len() {
        Some(s[i])
    } else {
        None
    }
}

/// Whether the mark at a place stands "behind a letter or a digit", other marks
/// between.
pub open spec fn marks(s: Text, i: int) -> bool
    decreases i + 1,
{
    if 0 <= i < s.len() {
        if category(s[i]) == ('M', 'n') {
            marks(s, i - 1)
        } else {
            category(s[i]).0 == 'L' || category(s[i]) == ('N', 'd')
        }
    } else {
        false
    }
}

/// Whether the character at a place belongs to a word.
pub open spec fn in_word(of: Edge, s: Text, i: int) -> bool {
    match char_at(s, i) {
        None => false,
        Some(c) => match of {
            Edge::Ascii => among(Named::Word, c),
            Edge::Java => among(Named::Word, c) || (category(c) == ('M', 'n') && marks(s, i)),
            Edge::Unicode => among(Named::UnicodeWord, c),
            Edge::NoJoiner => word_character(c),
        },
    }
}

/// Whether a place of the text is one of these.
#[verifier::opaque_outside_module]
pub open spec fn is_place(of: Place, s: Text, at: int) -> bool {
    let n = s.len();
    let before = char_at(s, at - 1);
    let after = char_at(s, at);
    let newline_before = before == Some('\n');
    let newline_after = after == Some('\n');
    // "U+000D U+000A together, between which there is no place."
    let within = before == Some('\r') && newline_after;
    let ends_before = before is Some && among(Named::LineEnd, before->0) && !within;
    let ends_after = after is Some && among(Named::LineEnd, after->0) && !within;
    match of {
        Place::Start => at == 0,
        Place::End => at == n,
        Place::AfterNewline => at == 0 || newline_before,
        Place::BeforeNewline => at == n || newline_after,
        Place::LineStart => at == 0 || (newline_before && at < n),
        Place::LastNewline => at == n || (newline_after && at == n - 1),
        Place::RubyLineEnd => newline_after || (at == n && !newline_before),
        Place::JavaLineStart => at < n && (at == 0 || ends_before),
        Place::JavaLineEnd => at == n || ends_after,
        Place::LastLineEnd => at == n || (ends_after && (at == n - 1 || (at == n - 2 && after
            == Some('\r') && char_at(s, at + 1) == Some('\n')))),
        Place::Edge(of, edge) => (in_word(of, s, at - 1) != in_word(of, s, at)) == edge,
    }
}

/// Whether what a group holds "stands here".
pub open spec fn stands(s: Text, case: Case, held: (nat, nat), at: nat) -> bool {
    &&& held.0 <= held.1 <= s.len()
    &&& at + (held.1 - held.0) <= s.len()
    &&& forall|k: int| 0 <= k < held.1 - held.0 ==> alike(case, s[at + k], #[trigger] s[held.0 + k])
}

/// What an outcome leads to, for each of some outcomes in order.
pub open spec fn each(of: Seq<State>, then: spec_fn(State) -> Seq<State>) -> Seq<State>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        then(of[0]) + each(of.skip(1), then)
    }
}

/// Whether an outcome is one that is looked for.
pub open spec fn wanted(want: Want, x: State) -> bool {
    match want {
        Want::Any => true,
        Want::EndsAt(at) => x.at == at,
        Want::Past(at) => x.at > at,
    }
}

/// The first of some outcomes that is wanted.
pub open spec fn first_of(of: Seq<State>, want: Want) -> Option<State>
    decreases of.len(),
{
    if of.len() == 0 {
        None
    } else if wanted(want, of[0]) {
        Some(of[0])
    } else {
        first_of(of.skip(1), want)
    }
}

/// One state, or none.
pub open spec fn only(of: Option<State>) -> Seq<State> {
    match of {
        Some(x) => seq![x],
        None => Seq::empty(),
    }
}

/// "The group now holds what lies between."
pub open spec fn holding(x: State, number: nat, from: nat) -> State {
    if 0 < number <= x.groups.len() {
        State { at: x.at, groups: x.groups.update(number - 1, Some((from, x.at))) }
    } else {
        x
    }
}

/// Every place from one on where none of some outcomes ends.
pub open spec fn elsewhere(of: Seq<State>, st: State, to: nat, size: nat) -> Seq<State>
    decreases size + 1 - to,
{
    if to > size {
        Seq::empty()
    } else {
        (if first_of(of, Want::EndsAt(to)) is None {
            seq![State { at: to, groups: st.groups }]
        } else {
            Seq::empty()
        }) + elsewhere(of, st, to + 1, size)
    }
}

/// The places behind so many digits or more that write a number "from the
/// lesser of the two to the greater, and written as wide as they are when both
/// are as wide".
pub open spec fn numbers(s: Text, st: State, low: nat, high: nat, wide: nat, many: nat) -> Seq<
    State,
>
    decreases s.len() + 1 - st.at - many,
{
    if st.at + many > s.len() || leading(s.subrange(st.at as int, (st.at + many) as int)) < many {
        Seq::empty()
    } else {
        let digits = s.subrange(st.at as int, (st.at + many) as int);
        (if low <= digits_value(digits) <= high && (wide == 0 || wide == many) {
            seq![State { at: st.at + many, groups: st.groups }]
        } else {
            Seq::empty()
        }) + numbers(s, st, low, high, wide, many + 1)
    }
}

/// One pass less.
pub open spec fn less(of: Option<nat>) -> Option<nat> {
    match of {
        Some(n) if n > 0 => Some((n - 1) as nat),
        _ => of,
    }
}

/// The groups of a state, with one more held.
pub open spec fn and_hold(number: nat, from: nat) -> spec_fn(State) -> Seq<State> {
    |x: State| seq![holding(x, number, from)]
}

/// A state where some other outcome ends, too.
pub open spec fn and_meet(other: Seq<State>) -> spec_fn(State) -> Seq<State> {
    |x: State|
        if first_of(other, Want::EndsAt(x.at)) is Some {
            seq![x]
        } else {
            Seq::empty()
        }
}

/// The outcomes of a part from each state.
pub open spec fn and_then(b: Tree, s: Text) -> spec_fn(State) -> Seq<State>
    decreases b, 0nat, 1nat,
{
    |x: State| outcomes(b, s, x)
}

/// "Its **outcomes**: a list of states, the preferred first."
pub open spec fn outcomes(t: Tree, s: Text, st: State) -> Seq<State>
    decreases t, 0nat, 0nat,
{
    match t {
        Tree::Empty => seq![st],
        // "Leads behind the next character when it takes it, and else nowhere."
        Tree::One(parts, negated) => if st.at < s.len() && takes(parts, negated, s[st.at as int]) {
            seq![State { at: st.at + 1, groups: st.groups }]
        } else {
            Seq::empty()
        },
        // "A place leads to the same state, where it is one."
        Tree::At(place) => if is_place(place, s, st.at as int) {
            seq![st]
        } else {
            Seq::empty()
        },
        // "Leads behind the text its group holds, when that stands here, and
        // nowhere when the group holds nothing."
        Tree::Back(number, case) => if 0 < number <= st.groups.len() {
            match st.groups[number - 1] {
                Some(held) if stands(s, case, held, st.at) => seq![
                    State { at: (st.at + held.1 - held.0) as nat, groups: st.groups },
                ],
                _ => Seq::empty(),
            }
        } else {
            Seq::empty()
        },
        // "For each outcome of A in order, the outcomes of B from there."
        Tree::Row(a, b) => each(outcomes(*a, s, st), and_then(*b, s)),
        // "The outcomes of the first, then of the second, and so on."
        Tree::Either(a, b) => outcomes(*a, s, st) + outcomes(*b, s, st),
        Tree::Group(None, a) => outcomes(*a, s, st),
        // "The outcomes of what is in it, where the group now holds what lies
        // between."
        Tree::Group(Some(number), a) => each(outcomes(*a, s, st), and_hold(number, st.at)),
        Tree::Repeat(a, least, most, how, once) => {
            let found = passes(*a, s, least, most, how is Lazy, once, false, st);
            // "Keep their first outcome only."
            if how is Possessive {
                only(first_of(found, Want::Any))
            } else {
                found
            }
        },
        Tree::Atomic(a) => only(first_of(outcomes(*a, s, st), Want::Any)),
        // "Leads to the same place when what is in it has an outcome, with the
        // groups of the first. […] The negated ones do when there is no such
        // outcome."
        Tree::Ahead(a, negated) => match first_of(outcomes(*a, s, st), Want::Any) {
            Some(x) if !negated => seq![State { at: st.at, groups: x.groups }],
            None if negated => seq![st],
            _ => Seq::empty(),
        },
        // "When what is in it leads here from some earlier place or this one."
        Tree::Behind(a, negated, least, most) => {
            let from = if most <= st.at {
                (st.at - most) as nat
            } else {
                0
            };
            if negated != leads_here(*a, s, st, from, least) {
                seq![st]
            } else {
                Seq::empty()
            }
        },
        Tree::Both(a, b) => each(outcomes(*a, s, st), and_meet(outcomes(*b, s, st))),
        Tree::Not(a) => elsewhere(outcomes(*a, s, st), st, st.at, s.len()),
        Tree::Number(low, high, wide) => numbers(s, st, low, high, wide, 1),
    }
}

/// How far the end of the text is, and one more.
pub open spec fn room(s: Text, at: nat) -> nat {
    if at <= s.len() {
        (s.len() - at + 1) as nat
    } else {
        1
    }
}

/// Where a repetition can lead that has still `least` to `most` passes to
/// take, `later` when it has taken one.
pub open spec fn passes(
    a: Tree,
    s: Text,
    least: nat,
    most: Option<nat>,
    lazy: bool,
    once: bool,
    later: bool,
    st: State,
) -> Seq<State>
    decreases a, room(s, st.at), 2nat,
{
    if most == Some(0nat) {
        seq![st]
    } else {
        let on = each(outcomes(a, s, st), and_go_on(a, s, least, most, lazy, once, later, st.at));
        // "A repetition that still needs a pass takes one. One that may stop or
        // go on prefers to go on when greedy, and to stop when lazy."
        if least > 0 {
            on
        } else if lazy {
            seq![st] + on
        } else {
            on + seq![st]
        }
    }
}

/// Where it can lead from each state behind a pass that started at `from`.
pub open spec fn and_go_on(
    a: Tree,
    s: Text,
    least: nat,
    most: Option<nat>,
    lazy: bool,
    once: bool,
    later: bool,
    from: nat,
) -> spec_fn(State) -> Seq<State>
    decreases a, room(s, from), 1nat,
{
    |x: State| behind_pass(a, s, least, most, lazy, once, later, from, x)
}

/// Where it can lead behind a pass that started at `from`.
pub open spec fn behind_pass(
    a: Tree,
    s: Text,
    least: nat,
    most: Option<nat>,
    lazy: bool,
    once: bool,
    later: bool,
    from: nat,
    x: State,
) -> Seq<State>
    decreases a, room(s, from), 0nat,
{
    if from < x.at && x.at <= s.len() {
        passes(a, s, less(Some(least))->0, less(most), lazy, once, true, x)
    } else if once && later {
        // "In `re2`, `rust` and `kusto` such a pass leads nowhere, unless it is the
        // first."
        Seq::empty()
    } else {
        // "Behind a pass that took no character it stops, however many passes
        // it still needs."
        seq![x]
    }
}

/// Whether a pattern leads to a state's place from a place between `from` and
/// `least` characters before it.
pub open spec fn leads_here(a: Tree, s: Text, st: State, from: nat, least: nat) -> bool
    decreases a, st.at + 1 - from, 1nat,
{
    from + least <= st.at && (first_of(
        outcomes(a, s, State { at: from, groups: st.groups }),
        Want::EndsAt(st.at),
    ) is Some || leads_here(a, s, st, from + 1, least))
}

/// A match: where it starts, and the state it ends in.
pub ghost struct Found {
    /// Where it starts.
    pub start: nat,
    /// Its end, and what its groups hold.
    pub end: State,
}

/// A place "with no group holding anything at first".
pub open spec fn fresh(at: nat, groups: nat) -> State {
    State { at, groups: Seq::new(groups, |i: int| None) }
}

/// The first wanted outcome from a place.
pub open spec fn from_here(t: Tree, s: Text, groups: nat, at: nat, want: Want) -> Option<State> {
    first_of(outcomes(t, s, fresh(at, groups)), want)
}

/// The matches from a place on, `last` being where the last one ended: "the
/// first match is that from the earliest place", and "the next match is looked
/// for from the end of the last one".
pub open spec fn matches_from(
    dialect: Dialect,
    t: Tree,
    s: Text,
    groups: nat,
    at: nat,
    last: Option<nat>,
) -> Seq<Found>
    decreases s.len() + 1 - at,
{
    if at > s.len() {
        Seq::empty()
    } else {
        match from_here(t, s, groups, at, Want::Any) {
            Some(x) if at < x.at && x.at <= s.len() => seq![Found { start: at, end: x }]
                + matches_from(dialect, t, s, groups, x.at, Some(x.at)),
            // "In `re2`, `rust` and `kusto` […] a match that is empty and stands right
            // behind the last one does not count."
            Some(x) if !((dialect is Re2 || dialect is Kusto || dialect is Rust) && last == Some(
                at,
            )) => seq![Found { start: at, end: x }] + match from_here(
                t,
                s,
                groups,
                at,
                Want::Past(at),
            ) {
                // "In `pcre`, first at the same place, for the first outcome
                // there that takes a character."
                Some(y) if dialect is Pcre && at < y.at && y.at <= s.len() => seq![
                    Found { start: at, end: y },
                ] + matches_from(dialect, t, s, groups, y.at, Some(y.at)),
                _ => matches_from(dialect, t, s, groups, at + 1, Some(at)),
            },
            _ => matches_from(dialect, t, s, groups, at + 1, last),
        }
    }
}

/// The matches of a pattern in a text; of the whole text, "the first outcome
/// from the start of the text that ends at its end".
pub open spec fn all_matches(dialect: Dialect, t: Tree, s: Text, groups: nat, whole: bool) -> Seq<
    Found,
> {
    if whole {
        match from_here(t, s, groups, 0, Want::EndsAt(s.len())) {
            Some(x) => seq![Found { start: 0, end: x }],
            None => Seq::empty(),
        }
    } else {
        matches_from(dialect, t, s, groups, 0, None)
    }
}

/// Whether a state is one of a text, at a place from this one on.
pub open spec fn is_in(x: State, s: Text, from: nat, groups: nat) -> bool {
    &&& from <= x.at <= s.len()
    &&& x.groups.len() == groups
    &&& forall|i: int|
        0 <= i < x.groups.len() ==> (#[trigger] x.groups[i] matches Some((a, b)) ==> a <= b
            <= s.len())
}

/// Whether some states all are.
pub open spec fn are_in(of: Seq<State>, s: Text, from: nat, groups: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_in(#[trigger] of[i], s, from, groups)
}

/// What each leads to is, when what one leads to is.
proof fn lemma_each_in(
    of: Seq<State>,
    then: spec_fn(State) -> Seq<State>,
    s: Text,
    from: nat,
    groups: nat,
)
    requires
        forall|i: int| 0 <= i < of.len() ==> are_in(then(#[trigger] of[i]), s, from, groups),
    ensures
        are_in(each(of, then), s, from, groups),
    decreases of.len(),
{
    if of.len() > 0 {
        assert(are_in(then(of[0]), s, from, groups));
        assert forall|i: int| 0 <= i < of.skip(1).len() implies are_in(
            then(#[trigger] of.skip(1)[i]),
            s,
            from,
            groups,
        ) by {
            assert(of.skip(1)[i] == of[i + 1]);
        }
        lemma_each_in(of.skip(1), then, s, from, groups);
    }
}

/// The first that is wanted is one of them.
pub proof fn first_in(of: Seq<State>, want: Want, s: Text, from: nat, groups: nat)
    requires
        are_in(of, s, from, groups),
    ensures
        first_of(of, want) matches Some(x) ==> is_in(x, s, from, groups) && wanted(want, x),
    decreases of.len(),
{
    if of.len() > 0 {
        assert(is_in(of[0], s, from, groups));
        assert forall|i: int| 0 <= i < of.skip(1).len() implies is_in(
            #[trigger] of.skip(1)[i],
            s,
            from,
            groups,
        ) by {
            assert(of.skip(1)[i] == of[i + 1]);
        }
        first_in(of.skip(1), want, s, from, groups);
    }
}

/// The places where some outcomes do not end are places of the text.
proof fn lemma_elsewhere_in(of: Seq<State>, s: Text, st: State, to: nat, groups: nat)
    requires
        is_in(st, s, 0, groups),
        st.at <= to,
    ensures
        are_in(elsewhere(of, st, to, s.len()), s, st.at, groups),
    decreases s.len() + 1 - to,
{
    if to <= s.len() {
        lemma_elsewhere_in(of, s, st, to + 1, groups);
        assert(is_in(State { at: to, groups: st.groups }, s, st.at, groups));
    }
}

/// So are those behind a number.
proof fn lemma_numbers_in(
    s: Text,
    st: State,
    low: nat,
    high: nat,
    wide: nat,
    many: nat,
    groups: nat,
)
    requires
        is_in(st, s, 0, groups),
    ensures
        are_in(numbers(s, st, low, high, wide, many), s, st.at, groups),
    decreases s.len() + 1 - st.at - many,
{
    if st.at + many <= s.len() {
        lemma_numbers_in(s, st, low, high, wide, many + 1, groups);
        assert(is_in(State { at: st.at + many, groups: st.groups }, s, st.at, groups));
    }
}

/// "An outcome is a place of the text", from where it started on, and what a
/// group holds stands in the text.
pub proof fn outcomes_in(t: Tree, s: Text, st: State, groups: nat)
    requires
        is_in(st, s, 0, groups),
    ensures
        are_in(outcomes(t, s, st), s, st.at, groups),
    decreases t, 0nat, 0nat,
{
    match t {
        Tree::Row(a, b) => {
            let of = outcomes(*a, s, st);
            outcomes_in(*a, s, st, groups);
            assert forall|i: int| 0 <= i < of.len() implies are_in(
                and_then(*b, s)(#[trigger] of[i]),
                s,
                st.at,
                groups,
            ) by {
                assert(is_in(of[i], s, st.at, groups));
                outcomes_in(*b, s, of[i], groups);
                assert forall|k: int| 0 <= k < outcomes(*b, s, of[i]).len() implies is_in(
                    #[trigger] outcomes(*b, s, of[i])[k],
                    s,
                    st.at,
                    groups,
                ) by {
                    assert(is_in(outcomes(*b, s, of[i])[k], s, of[i].at, groups));
                }
            }
            lemma_each_in(of, and_then(*b, s), s, st.at, groups);
        },
        Tree::Either(a, b) => {
            outcomes_in(*a, s, st, groups);
            outcomes_in(*b, s, st, groups);
        },
        Tree::Group(None, a) => {
            outcomes_in(*a, s, st, groups);
        },
        Tree::Group(Some(number), a) => {
            let of = outcomes(*a, s, st);
            outcomes_in(*a, s, st, groups);
            assert forall|i: int| 0 <= i < of.len() implies are_in(
                and_hold(number, st.at)(#[trigger] of[i]),
                s,
                st.at,
                groups,
            ) by {
                assert(is_in(of[i], s, st.at, groups));
                assert(is_in(holding(of[i], number, st.at), s, st.at, groups));
            }
            lemma_each_in(of, and_hold(number, st.at), s, st.at, groups);
        },
        Tree::Repeat(a, least, most, how, once) => {
            passes_in(*a, s, least, most, how is Lazy, once, false, st, groups);
            first_in(
                passes(*a, s, least, most, how is Lazy, once, false, st),
                Want::Any,
                s,
                st.at,
                groups,
            );
        },
        Tree::Atomic(a) | Tree::Ahead(a, _) => {
            outcomes_in(*a, s, st, groups);
            first_in(outcomes(*a, s, st), Want::Any, s, st.at, groups);
        },
        Tree::Both(a, b) => {
            let of = outcomes(*a, s, st);
            let then = and_meet(outcomes(*b, s, st));
            outcomes_in(*a, s, st, groups);
            assert forall|i: int| 0 <= i < of.len() implies are_in(
                then(#[trigger] of[i]),
                s,
                st.at,
                groups,
            ) by {
                assert(is_in(of[i], s, st.at, groups));
            }
            lemma_each_in(of, then, s, st.at, groups);
        },
        Tree::Not(a) => {
            lemma_elsewhere_in(outcomes(*a, s, st), s, st, st.at, groups);
        },
        Tree::Number(low, high, wide) => {
            lemma_numbers_in(s, st, low, high, wide, 1, groups);
        },
        _ => {},
    }
}

/// The same of a repetition's.
proof fn passes_in(
    a: Tree,
    s: Text,
    least: nat,
    most: Option<nat>,
    lazy: bool,
    once: bool,
    later: bool,
    st: State,
    groups: nat,
)
    requires
        is_in(st, s, 0, groups),
    ensures
        are_in(passes(a, s, least, most, lazy, once, later, st), s, st.at, groups),
    decreases a, room(s, st.at), 2nat,
{
    if most != Some(0nat) {
        let of = outcomes(a, s, st);
        let then = and_go_on(a, s, least, most, lazy, once, later, st.at);
        outcomes_in(a, s, st, groups);
        assert forall|i: int| 0 <= i < of.len() implies are_in(
            then(#[trigger] of[i]),
            s,
            st.at,
            groups,
        ) by {
            let x = of[i];
            assert(is_in(x, s, st.at, groups));
            if st.at < x.at {
                let (l, m) = (less(Some(least))->0, less(most));
                passes_in(a, s, l, m, lazy, once, true, x, groups);
                let more = passes(a, s, l, m, lazy, once, true, x);
                assert forall|k: int| 0 <= k < more.len() implies is_in(
                    #[trigger] more[k],
                    s,
                    st.at,
                    groups,
                ) by {
                    assert(is_in(more[k], s, x.at, groups));
                }
                assert(then(x) == more);
            }
        }
        lemma_each_in(of, then, s, st.at, groups);
    }
}

/// How many groups of a pattern capture.
pub open spec fn captures(t: Tree) -> nat
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) | Tree::Both(a, b) => captures(*a) + captures(*b),
        Tree::Group(number, a) => captures(*a) + if number is Some {
            1nat
        } else {
            0
        },
        Tree::Repeat(a, _, _, _, _)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _)
        | Tree::Not(a) => captures(*a),
        _ => 0,
    }
}

/// The fewest characters it takes.
pub open spec fn narrowest(t: Tree) -> nat
    decreases t,
{
    match t {
        Tree::One(_, _) => 1,
        Tree::Row(a, b) => narrowest(*a) + narrowest(*b),
        Tree::Either(a, b) => if narrowest(*a) <= narrowest(*b) {
            narrowest(*a)
        } else {
            narrowest(*b)
        },
        Tree::Group(_, a) | Tree::Atomic(a) => narrowest(*a),
        Tree::Repeat(a, least, _, _, _) => narrowest(*a) * least,
        _ => 0,
    }
}

/// The most, `None` when no number is.
pub open spec fn widest(t: Tree) -> Option<nat>
    decreases t,
{
    match t {
        Tree::Empty | Tree::At(_) | Tree::Ahead(_, _) | Tree::Behind(_, _, _, _) => Some(0),
        Tree::One(_, _) => Some(1),
        Tree::Row(a, b) => match (widest(*a), widest(*b)) {
            (Some(x), Some(y)) => Some(x + y),
            _ => None,
        },
        Tree::Either(a, b) => match (widest(*a), widest(*b)) {
            (Some(x), Some(y)) => Some(
                if x <= y {
                    y
                } else {
                    x
                },
            ),
            _ => None,
        },
        Tree::Group(_, a) | Tree::Atomic(a) => widest(*a),
        Tree::Repeat(a, _, most, _, _) => if widest(*a) == Some(0nat) || most == Some(0nat) {
            Some(0)
        } else {
            match (widest(*a), most) {
                (Some(x), Some(n)) => Some(x * n),
                _ => None,
            }
        },
        _ => None,
    }
}

} // verus!
