//! What a Sigma rule means, apart from its lowering: the specification's sentences, and the
//! profile's answers (`data/catalogs/sigma/mir/profile.toml`), as definitions.
//!
//! Nothing here speaks of a module, and the lowering is proved to say the same. What Sigma leaves
//! to a product is asked of the environment, under the name of the profile's open value.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, fold, glob};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

/// A character of a value, or a wildcard.
pub ghost enum Sym {
    /// This character.
    Is(char),
    /// `*`: "to replace an unbounded length wildcard".
    Any,
    /// `?`: "to replace a single mandatory character".
    One,
}

/// Whether a backslash before a character says that it is a plain one: "if you want to express a
/// plain wildcard `*` or `?`", and "backslashes before a wildcard".
pub open spec fn escapable(c: char) -> bool {
    c == '*' || c == '?' || c == '\\'
}

/// A value as a rule writes it: "plain backslash not followed by a wildcard can be expressed as
/// single `\`".
pub open spec fn written(text: Text) -> Seq<Sym>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text[0] == '\\' && text.len() > 1 && escapable(text[1]) {
        seq![Sym::Is(text[1])] + written(text.skip(2))
    } else {
        let first = if text[0] == '*' {
            Sym::Any
        } else if text[0] == '?' {
            Sym::One
        } else {
            Sym::Is(text[0])
        };
        seq![first] + written(text.skip(1))
    }
}

/// A text without wildcards.
pub open spec fn itself(text: Text) -> Seq<Sym> {
    text.map_values(|c: char| Sym::Is(c))
}

/// With anything before it.
pub open spec fn open_start(of: Seq<Sym>) -> Seq<Sym> {
    if of.len() > 0 && of[0] is Any {
        of
    } else {
        seq![Sym::Any] + of
    }
}

/// With anything after it.
pub open spec fn open_end(of: Seq<Sym>) -> Seq<Sym> {
    if of.len() > 0 && of.last() is Any {
        of
    } else {
        of.push(Sym::Any)
    }
}

/// What a wildcard or a character asks of a text whose letters are folded.
pub open spec fn asks_one(of: Sym, case: Case) -> Piece {
    match of {
        Sym::Is(c) => Piece::Is(fold(case, seq![c])),
        Sym::Any => Piece::Run,
        Sym::One => Piece::One,
    }
}

/// The same of a whole value.
pub open spec fn asks(of: Seq<Sym>, case: Case) -> Seq<Piece> {
    of.map_values(|one: Sym| asks_one(one, case))
}

/// Whether a text is a value: the whole of it, letter case as `case` has it.
pub open spec fn is_like(text: Text, of: Seq<Sym>, case: Case) -> bool {
    glob(fold(case, text), asks(of, case))
}

} // verus!
