//! The modifiers of an entry of a search, by name: `endswith` in `Image|endswith: '\a.exe'`.
//!
//! What is proved: a name is read as the modifier that [`modifier_of`] says. What each of them
//! means is in `meaning`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::DatePart;
use opentide_sigma::rule::Word;
use vstd::prelude::*;

/// A comparison of size.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Size {
    /// `lt`.
    Lt,
    /// `lte`.
    Le,
    /// `gt`.
    Gt,
    /// `gte`.
    Ge,
}

/// A modifier.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Modifier {
    /// `all`: every value, and not one of them.
    All,
    /// `neq`: none of the values.
    Neq,
    /// `cased`: letter case matters.
    Cased,
    /// `exists`: whether the field is there.
    Exists,
    /// `lt` and the others.
    Size(Size),
    /// `hour` and the others: a part of a time.
    Part(DatePart),
    /// `windash`: a dash is any of five.
    Windash,
    /// `re`: the value is a regular expression.
    Re,
    /// `contains`: anything may stand before and after it.
    Contains,
    /// `startswith`: anything may stand after it.
    StartsWith,
    /// `endswith`: anything may stand before it.
    EndsWith,
    /// `i`: a regular expression without regard to letter case.
    AnyCase,
    /// `m`: its `^` and `$` are those of a line.
    Lines,
    /// `s`: its `.` is a line's end too.
    Dots,
    /// `utf16le`, `wide` and, with the high byte first, `utf16be`.
    Wide(bool),
    /// `utf16`: with a byte order mark.
    Marked,
    /// `base64`.
    Base64,
    /// `base64offset`.
    Base64Offset,
    /// `cidr`: the value is a network.
    Cidr,
    /// `fieldref`: the value is the name of another field.
    FieldRef,
    /// `expand`: a pipeline fills its placeholders.
    Expand,
    /// One without a lowering.
    Other,
}

/// The two readings of `windash`, and a third that says the second where a value has many dashes.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Reading {
    /// pySigma's: a `-` or `/` that starts a flag is any of the five, and no other.
    Flags,
    /// The specification's: "all possible permutations".
    Every,
    /// Every dash of the value and of the field is one and the same.
    Alike,
}

verus! {

/// The modifier of a name, as the specification and pySigma have them.
pub open spec fn modifier_of(name: Text) -> Modifier {
    if name == "all"@ {
        Modifier::All
    } else if name == "neq"@ {
        Modifier::Neq
    } else if name == "cased"@ {
        Modifier::Cased
    } else if name == "exists"@ {
        Modifier::Exists
    } else if name == "lt"@ {
        Modifier::Size(Size::Lt)
    } else if name == "lte"@ {
        Modifier::Size(Size::Le)
    } else if name == "gt"@ {
        Modifier::Size(Size::Gt)
    } else if name == "gte"@ {
        Modifier::Size(Size::Ge)
    } else if name == "minute"@ {
        Modifier::Part(DatePart::Minute)
    } else if name == "hour"@ {
        Modifier::Part(DatePart::Hour)
    } else if name == "day"@ {
        Modifier::Part(DatePart::Day)
    } else if name == "month"@ {
        Modifier::Part(DatePart::Month)
    } else if name == "year"@ {
        Modifier::Part(DatePart::Year)
    } else if name == "windash"@ {
        Modifier::Windash
    } else if name == "re"@ {
        Modifier::Re
    } else if name == "contains"@ {
        Modifier::Contains
    } else if name == "startswith"@ {
        Modifier::StartsWith
    } else if name == "endswith"@ {
        Modifier::EndsWith
    } else if name == "i"@ || name == "ignorecase"@ {
        Modifier::AnyCase
    } else if name == "m"@ || name == "multiline"@ {
        Modifier::Lines
    } else if name == "s"@ || name == "dotall"@ {
        Modifier::Dots
    } else if name == "utf16le"@ || name == "wide"@ {
        Modifier::Wide(false)
    } else if name == "utf16be"@ {
        Modifier::Wide(true)
    } else if name == "utf16"@ {
        Modifier::Marked
    } else if name == "base64"@ {
        Modifier::Base64
    } else if name == "base64offset"@ {
        Modifier::Base64Offset
    } else if name == "cidr"@ {
        Modifier::Cidr
    } else if name == "fieldref"@ {
        Modifier::FieldRef
    } else if name == "expand"@ {
        Modifier::Expand
    } else {
        Modifier::Other
    }
}

/// The modifiers of an entry, in the order written.
pub open spec fn modifiers(of: Seq<Word>) -> Seq<Modifier> {
    of.map_values(|word: Word| modifier_of(word.text@))
}

} // verus!
/// Whether two texts are the same.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
fn same(a: &str, b: &str) -> bool {
    a == b
}

/// Reads the name of a modifier.
#[verus_spec(r =>
    ensures
        r == modifier_of(name@),
)]
fn named(name: &str) -> Modifier {
    if same(name, "all") {
        Modifier::All
    } else if same(name, "neq") {
        Modifier::Neq
    } else if same(name, "cased") {
        Modifier::Cased
    } else if same(name, "exists") {
        Modifier::Exists
    } else if same(name, "lt") {
        Modifier::Size(Size::Lt)
    } else if same(name, "lte") {
        Modifier::Size(Size::Le)
    } else if same(name, "gt") {
        Modifier::Size(Size::Gt)
    } else if same(name, "gte") {
        Modifier::Size(Size::Ge)
    } else if same(name, "minute") {
        Modifier::Part(DatePart::Minute)
    } else if same(name, "hour") {
        Modifier::Part(DatePart::Hour)
    } else if same(name, "day") {
        Modifier::Part(DatePart::Day)
    } else if same(name, "month") {
        Modifier::Part(DatePart::Month)
    } else if same(name, "year") {
        Modifier::Part(DatePart::Year)
    } else if same(name, "windash") {
        Modifier::Windash
    } else if same(name, "re") {
        Modifier::Re
    } else if same(name, "contains") {
        Modifier::Contains
    } else if same(name, "startswith") {
        Modifier::StartsWith
    } else if same(name, "endswith") {
        Modifier::EndsWith
    } else if same(name, "i") || same(name, "ignorecase") {
        Modifier::AnyCase
    } else if same(name, "m") || same(name, "multiline") {
        Modifier::Lines
    } else if same(name, "s") || same(name, "dotall") {
        Modifier::Dots
    } else if same(name, "utf16le") || same(name, "wide") {
        Modifier::Wide(false)
    } else if same(name, "utf16be") {
        Modifier::Wide(true)
    } else if same(name, "utf16") {
        Modifier::Marked
    } else if same(name, "base64") {
        Modifier::Base64
    } else if same(name, "base64offset") {
        Modifier::Base64Offset
    } else if same(name, "cidr") {
        Modifier::Cidr
    } else if same(name, "fieldref") {
        Modifier::FieldRef
    } else if same(name, "expand") {
        Modifier::Expand
    } else {
        Modifier::Other
    }
}

/// Whether a modifier leaves the dashes of a value to be compared as they are.
#[verus_spec(r =>
    ensures
        r == super::meaning::leaves_dashes(m),
)]
pub(super) const fn leaves(m: Modifier) -> bool {
    matches!(
        m,
        Modifier::All
            | Modifier::Neq
            | Modifier::Cased
            | Modifier::Windash
            | Modifier::Contains
            | Modifier::StartsWith
            | Modifier::EndsWith
    )
}

/// Reads those of an entry.
#[verus_spec(r =>
    ensures
        r@ == modifiers(of@),
)]
pub(super) fn read(of: &[Word]) -> Vec<Modifier> {
    let mut out = Vec::with_capacity(of.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of@.len(),
            out@ =~= modifiers(of@).take(n as int),
        decreases of@.len() - n
    ))]
    while n < of.len() {
        out.push(named(&of[n].text));
        n += 1;
    }
    proof! { assert(modifiers(of@).take(n as int) =~= modifiers(of@)); }
    out
}
