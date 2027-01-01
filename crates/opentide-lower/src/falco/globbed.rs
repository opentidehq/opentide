//! How a glob of Falco, and a path of `pmatch`, are written as a regular
//! expression. The parts of a glob, as [`super::fnmatch`] reads them, are gathered
//! into pieces, and each piece is written on its own.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::pattern::Named;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::fnmatch::{Member, Part, components, has, is_globbed, parts};

verus! {

/// The most `?` in a run. Each more doubles the pattern.
pub open spec fn max_marks() -> nat {
    6
}

/// A piece of a glob, with its texts as they are written.
pub ghost enum Piece {
    /// Characters as themselves.
    Text(Text),
    /// One of the members of a bracket.
    Of(Text),
    /// A run of wildcards.
    Wild(Run),
}

/// Wildcards that stand together.
pub ghost struct Run {
    /// A `*` before the negated brackets among them.
    pub before: bool,
    /// And one after them.
    pub after: bool,
    /// How many `?`.
    pub marks: nat,
    /// The members of the negated brackets.
    pub but: Seq<Text>,
}

// Brackets.
/// A member of a class as it stands in one of RE2.
pub open spec fn in_class(c: char) -> Text {
    if c == '\\' || c == ']' || c == '^' || c == '-' || c == '[' || c == '&' || c == '~' || c
        == '|' {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// What a named class has in the C locale.
pub open spec fn named_text(of: Named) -> Text {
    match of {
        Named::Alnum => "0-9A-Za-z"@,
        Named::Alpha => "A-Za-z"@,
        Named::Blank => "\\x09 "@,
        Named::Cntrl => "\\x00-\\x1f\\x7f"@,
        Named::Digit => "0-9"@,
        Named::Graph => "\\x21-\\x7e"@,
        Named::Lower => "a-z"@,
        Named::Print => "\\x20-\\x7e"@,
        Named::Punct => "\\x21-\\x2f\\x3a-\\x40\\x5b-\\x60\\x7b-\\x7e"@,
        Named::SpacePerl => "\\x09-\\x0d "@,
        Named::Upper => "A-Z"@,
        Named::Xdigit => "0-9A-Fa-f"@,
        // No other is a class of the C library.
        _ => Seq::empty(),
    }
}

/// A member as it is written.
pub open spec fn member_text(of: Member) -> Text {
    match of {
        Member::Range(low, high) => if low == high {
            in_class(low)
        } else {
            in_class(low) + "-"@ + in_class(high)
        },
        Member::Class(of) => named_text(of),
        Member::Beyond | Member::Unsaid => Seq::empty(),
    }
}

/// The members of a bracket as they are written.
pub open spec fn members_text(of: Seq<Member>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        members_text(of.drop_last()) + member_text(of.last())
    }
}

/// Whether a small letter.
pub open spec fn is_small(c: char) -> bool {
    'a' <= c <= 'z'
}

/// Whether a capital.
pub open spec fn is_capital(c: char) -> bool {
    'A' <= c <= 'Z'
}

/// Whether RE2 under `(?i)` has other bytes for a member than `fnmatch` has with
/// `FNM_CASEFOLD`: the classes of one case, and a range with a letter whose ends
/// are not letters of one case.
pub open spec fn cased(of: Member) -> bool {
    match of {
        Member::Range(low, high) => {
            &&& !(is_small(low) && is_small(high) || is_capital(low) && is_capital(high))
            &&& (low <= 'z' && 'a' <= high || low <= 'Z' && 'A' <= high)
        },
        Member::Class(of) => of is Upper || of is Lower,
        Member::Beyond | Member::Unsaid => false,
    }
}

/// Whether a member is one a bracket is not written with: what is not said, with
/// `folds` a member of one case, and in a path the `/`, which no component has.
pub open spec fn unwritten_member(of: Member, negated: bool, folds: bool, path: bool) -> bool {
    ||| of is Beyond
    ||| of is Unsaid
    ||| folds && cased(of)
    ||| path && !negated && has(of, 0x2f, false)
}

/// Whether a bracket is not written.
pub open spec fn unwritten(of: Seq<Member>, negated: bool, folds: bool, path: bool) -> bool {
    exists|i: int| 0 <= i < of.len() && unwritten_member(#[trigger] of[i], negated, folds, path)
}

// Pieces.
/// The pieces with a run at their end, and that run.
pub open spec fn run_of(done: Seq<Piece>) -> (Seq<Piece>, Run) {
    if done.len() > 0 && done.last() is Wild {
        (done.drop_last(), done.last()->Wild_0)
    } else {
        (done, Run { before: false, after: false, marks: 0, but: Seq::empty() })
    }
}

/// A `*` behind the pieces.
pub open spec fn with_star(done: Seq<Piece>) -> Seq<Piece> {
    let (before, run) = run_of(done);
    before.push(
        Piece::Wild(
            if run.but.len() == 0 {
                Run { before: true, ..run }
            } else {
                Run { after: true, ..run }
            },
        ),
    )
}

/// A `?` behind them.
pub open spec fn with_mark(done: Seq<Piece>) -> Seq<Piece> {
    let (before, run) = run_of(done);
    before.push(Piece::Wild(Run { marks: run.marks + 1, ..run }))
}

/// A negated bracket behind them.
pub open spec fn with_but(done: Seq<Piece>, members: Text) -> Seq<Piece> {
    let (before, run) = run_of(done);
    before.push(Piece::Wild(Run { but: run.but.push(members), ..run }))
}

/// A character behind them.
pub open spec fn with_char(done: Seq<Piece>, c: char) -> Seq<Piece> {
    if done.len() > 0 && done.last() is Text {
        done.drop_last().push(Piece::Text(done.last()->Text_0.push(c)))
    } else {
        done.push(Piece::Text(seq![c]))
    }
}

/// One part more behind the pieces; `None` where it is not written.
pub open spec fn added(done: Seq<Piece>, one: Part, folds: bool, path: bool) -> Option<Seq<Piece>> {
    match one {
        Part::Is(c) => Some(with_char(done, c)),
        Part::Run => Some(with_star(done)),
        Part::One => Some(with_mark(done)),
        Part::Of(negated, members) => if unwritten(members, negated, folds, path) {
            None
        } else if negated {
            Some(with_but(done, members_text(members)))
        } else {
            Some(done.push(Piece::Of(members_text(members))))
        },
        // The C library reads it one of two ways, by the byte it is at.
        Part::Dangling(_) => None,
    }
}

/// Some parts more behind the pieces.
pub open spec fn gathered(done: Seq<Piece>, of: Seq<Part>, folds: bool, path: bool) -> Option<
    Seq<Piece>,
>
    decreases of.len(),
{
    if of.len() == 0 {
        Some(done)
    } else {
        match added(done, of[0], folds, path) {
            Some(done) => gathered(done, of.skip(1), folds, path),
            None => None,
        }
    }
}

/// The pieces with those of a text behind them.
pub open spec fn gathered_from(done: Seq<Piece>, p: Text, folds: bool, path: bool) -> Option<
    Seq<Piece>,
> {
    match parts(p) {
        Some(of) => gathered(done, of, folds, path),
        None => None,
    }
}

/// The pieces of a glob.
pub open spec fn gather(p: Text, folds: bool, path: bool) -> Option<Seq<Piece>> {
    gathered_from(Seq::empty(), p, folds, path)
}

// The text.
/// A character of a text as it stands in RE2, outside a class.
pub open spec fn sign_of(c: char) -> Text {
    if c == '\\' || c == '.' || c == '+' || c == '*' || c == '?' || c == '(' || c == ')' || c == '|'
        || c == '[' || c == ']' || c == '{' || c == '}' || c == '^' || c == '$' {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// A text with every metacharacter of RE2 escaped.
pub open spec fn escaped(t: Text) -> Text
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        escaped(t.drop_last()) + sign_of(t.last())
    }
}

/// Any number of bytes, as whole characters.
pub open spec fn any(path: bool) -> Text {
    if path {
        "[^/]*"@
    } else {
        ".*"@
    }
}

/// The characters of so many bytes.
pub open spec fn of_size(size: nat, path: bool) -> Text {
    if size == 1 {
        if path {
            "[\\x00-.0-\\x7f]"@
        } else {
            "[\\x00-\\x7f]"@
        }
    } else if size == 2 {
        "[\u{80}-\u{7ff}]"@
    } else if size == 3 {
        "[\u{800}-\u{ffff}]"@
    } else {
        "[\u{10000}-\u{10ffff}]"@
    }
}

/// `count` bytes, and with `more` any number after them, as whole characters.
pub open spec fn bytes(count: nat, more: bool, path: bool) -> Text
    decreases count, 1nat, 0nat,
{
    if count == 0 {
        if more {
            any(path)
        } else {
            Seq::empty()
        }
    } else if count == 1 {
        if !more {
            of_size(1, path)
        } else if path {
            "[^/]+"@
        } else {
            ".+"@
        }
    } else {
        "(?:"@ + choices(1, count, more, path) + ")"@
    }
}

/// The alternatives for `count` bytes, from the characters of `size` bytes on.
pub open spec fn choices(size: nat, count: nat, more: bool, path: bool) -> Text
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
        (if size > 1 {
            "|"@
        } else {
            Seq::empty()
        }) + of_size(size, path) + bytes(left, more, path) + choices(size + 1, count, more, path)
    }
}

/// A run of wildcards; `None` for one that is not written.
pub open spec fn run_text(run: Run, path: bool) -> Option<Text> {
    if run.but.len() == 0 && run.marks <= max_marks() {
        Some(bytes(run.marks, run.before, path))
    } else if run.but.len() == 1 && run.marks == 0 {
        let before = if run.before {
            any(path)
        } else {
            Seq::empty()
        };
        let after = if run.after {
            any(path)
        } else {
            Seq::empty()
        };
        let slash = if path {
            "/"@
        } else {
            Seq::empty()
        };
        // Next to a `*` it may take one byte of a longer character.
        let wide = if run.before || run.after {
            Seq::empty()
        } else {
            "\u{80}-\u{10ffff}"@
        };
        Some(before + "[^"@ + run.but[0] + slash + wide + "]"@ + after)
    } else {
        None
    }
}

/// A piece as it is written.
pub open spec fn piece_text(of: Piece, path: bool) -> Option<Text> {
    match of {
        Piece::Text(text) => Some(escaped(text)),
        Piece::Of(members) => Some("["@ + members + "]"@),
        Piece::Wild(run) => run_text(run, path),
    }
}

/// Some pieces as they are written.
pub open spec fn pieces_text(of: Seq<Piece>, path: bool) -> Option<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Some(Seq::empty())
    } else {
        match (pieces_text(of.drop_last(), path), piece_text(of.last(), path)) {
            (Some(before), Some(last)) => Some(before + last),
            _ => None,
        }
    }
}

/// A glob as it is written; in a `path`, its wildcards stay within a component.
pub open spec fn glob_text(p: Text, folds: bool, path: bool) -> Option<Text> {
    match gather(p, folds, path) {
        Some(of) => pieces_text(of, path),
        None => None,
    }
}

/// Whether the MIR reads a piece of a glob another way than `fnmatch` does.
pub open spec fn is_beyond(of: Piece) -> bool {
    match of {
        Piece::Text(_) => false,
        Piece::Of(_) => true,
        Piece::Wild(run) => run.but.len() > 0 || run.marks > 1 || (run.marks == 1 && !run.before),
    }
}

/// Whether one of some pieces is read another way.
pub open spec fn some_beyond(of: Seq<Piece>) -> bool {
    exists|i: int| 0 <= i < of.len() && is_beyond(#[trigger] of[i])
}

/// Whether a glob has a part that a module's globs do not: a bracket, or a `?`,
/// which is one byte for Falco; also one that is not written at all.
pub open spec fn beyond_glob(pattern: Text) -> bool {
    match gather(pattern, false, false) {
        Some(of) => some_beyond(of),
        None => true,
    }
}

/// A glob as a regular expression over the whole text, with the flag `s`.
pub open spec fn glob_regex(pattern: Text, folds: bool) -> Option<Text> {
    glob_text(pattern, folds, false)
}

/// Whether every character is a `*`.
pub open spec fn all_stars(of: Text) -> bool {
    forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] == '*'
}

/// A component of a path as it is written. No component of a path is empty, so
/// one of stars alone takes a byte at the least.
pub open spec fn component_text(of: Text) -> Option<Text> {
    if all_stars(of) {
        Some("[^/]+"@)
    } else if is_globbed(of) {
        glob_text(of, false, true)
    } else {
        Some(escaped(of))
    }
}

/// Some components, with slashes between them.
pub open spec fn components_text(of: Seq<Text>) -> Option<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Some(Seq::empty())
    } else {
        match (components_text(of.drop_last()), component_text(of.last())) {
            (Some(before), Some(last)) => Some(
                if of.len() == 1 {
                    last
                } else {
                    before + "/+"@ + last
                },
            ),
            _ => None,
        }
    }
}

/// What matches the paths under one, component by component.
pub open spec fn under_regex(path: Text) -> Option<Text> {
    match components_text(components(path)) {
        Some(of) => Some("/*"@ + of + "(/.*)?"@),
        None => None,
    }
}

} // verus!
