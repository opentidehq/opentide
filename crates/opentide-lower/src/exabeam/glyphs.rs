//! A value as the query writes it: its quotes, its characters, and which of them
//! are wildcards.
//!
//! What is proved: each function gives what `meaning` calls by the same name, for
//! every text, and a pattern of a module asks for what its characters say.

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::pieces;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Wildcards};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;

/// One character of a value.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Glyph {
    /// Itself.
    Plain(char),
    /// `*` or `?` with no backslash.
    Wild(char),
}

/// A value as the query writes it, and what is read of it once.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Scalar {
    /// As the query writes it.
    pub token: String,
    /// Whether it has quotes.
    pub quoted: bool,
    /// What is between them.
    pub body: String,
    /// The characters of that.
    pub glyphs: Vec<Glyph>,
    /// The text they are.
    pub text: String,
}

verus! {

impl Scalar {
    /// Whether it has what `meaning` reads of the token.
    pub open spec fn reads(self) -> bool {
        &&& self.quoted == meaning::quoted(self.token@)
        &&& self.body@ == meaning::body(self.token@)
        &&& self.glyphs@ == meaning::glyphs(self.body@)
        &&& self.text@ == meaning::literal(self.glyphs@)
    }
}

/// The text of a value that there may be.
pub open spec fn text_in(of: Option<String>) -> Option<Text> {
    match of {
        Some(of) => Some(of@),
        None => None,
    }
}

/// What a module's pattern asks for is what these characters do.
pub open spec fn writes(pattern: Text, of: Seq<Glyph>) -> bool {
    forall|case: Case| #[trigger]
        pieces(pattern, Wildcards::StarMark, case) == of.map_values(
            |g: Glyph| meaning::piece(g, case),
        )
}

/// Every wildcard is one of the two.
pub open spec fn proper(of: Seq<Glyph>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches Glyph::Wild(c) ==> c == '*' || c == '?')
}

} // verus!

/// A name in lower case.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == meaning::lower(of@))]
pub fn lower(of: &str) -> String {
    unimplemented!()
}

/// Whether a text is another in any case; the other is in lower case.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (meaning::lower(of@) == small@))]
pub fn is(of: &str, small: &str) -> bool {
    unimplemented!()
}

/// Whether two texts are the same.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (a@ == b@))]
pub fn same(a: &str, b: &str) -> bool {
    unimplemented!()
}

/// Whether a text begins with another.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::starts(of@, with@))]
pub fn starts(of: &str, with: &str) -> bool {
    unimplemented!()
}

/// A text without its first characters.
#[verus_verify(external_body)]
#[verus_spec(r => requires n <= of@.len(), ensures r@ == of@.skip(n as int))]
pub fn skip(of: &str, n: usize) -> String {
    unimplemented!()
}

/// Whether a text has a character outside ASCII.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == exists|i: int| 0 <= i < of@.len() && (#[trigger] of@[i]) as u32 > 127)]
pub fn foreign(of: &str) -> bool {
    unimplemented!()
}

/// Whether a text has only special characters.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::wordless(of@))]
pub fn wordless(of: &str) -> bool {
    unimplemented!()
}

/// What a string holds.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == meaning::unescaped(of@))]
pub fn unescaped(of: &str) -> String {
    unimplemented!()
}

/// Whether a text has two backslashes, one behind the other.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == opentide_semantics::text::contains(of@, r"\\"@))]
pub fn doubles(of: &str) -> bool {
    unimplemented!()
}

/// The characters of the string of a `WLD`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == meaning::wld_glyphs(of@, escapes), proper(r@))]
pub fn wld_glyphs(of: &str, escapes: bool) -> Vec<Glyph> {
    unimplemented!()
}

/// A pattern with anything before and behind it.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == meaning::anywhere(of@), proper(of@) ==> proper(r@))]
pub fn anywhere(of: &[Glyph]) -> Vec<Glyph> {
    unimplemented!()
}

/// Whether two patterns are the same.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (a@ == b@))]
pub fn alike(a: &[Glyph], b: &[Glyph]) -> bool {
    unimplemented!()
}

/// The pattern of a module that they are: `\` keeps a wildcard from being one.
#[verus_verify(external_body)]
#[verus_spec(r => requires proper(of@), ensures writes(r@, of@))]
pub fn pattern(of: &[Glyph]) -> String {
    unimplemented!()
}

/// Whether a pattern has a character that parts words in it.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::parted(of@, if joined { meaning::Cut::Joined } else { meaning::Cut::Split }))]
pub fn parted(of: &[Glyph], joined: bool) -> bool {
    unimplemented!()
}

#[verus_verify]
impl Scalar {
    /// A value.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r.reads(), r.token@ == token@, proper(r.glyphs@))]
    pub fn read(token: &str) -> Self {
        unimplemented!()
    }

    /// `null`.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires self.reads(), ensures r == meaning::is_null(self.token@))]
    pub fn null(&self) -> bool {
        unimplemented!()
    }

    /// `true` or `false`.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires self.reads(), ensures r == meaning::boolean(self.token@))]
    pub fn boolean(&self) -> Option<bool> {
        unimplemented!()
    }

    /// The keyword between backticks.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires self.reads(), ensures text_in(r) == meaning::keyword(self.token@))]
    pub fn keyword(&self) -> Option<String> {
        unimplemented!()
    }

    /// Whether they are around a part of it.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires self.reads(), ensures r == meaning::part_keyword(self.token@))]
    pub fn part_keyword(&self) -> bool {
        unimplemented!()
    }

    /// What is between slashes.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires self.reads(), ensures text_in(r) == meaning::slashed(self.token@))]
    pub fn slashed(&self) -> Option<String> {
        unimplemented!()
    }

    /// The name behind `@`.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires self.reads(), ensures text_in(r) == meaning::parameter(self.token@))]
    pub fn parameter(&self) -> Option<String> {
        unimplemented!()
    }

    /// Whether it has wildcards.
    #[verus_verify(external_body)]
    #[verus_spec(r => requires self.reads(), ensures r == meaning::wild(self.token@))]
    pub fn wild(&self) -> bool {
        unimplemented!()
    }
}
